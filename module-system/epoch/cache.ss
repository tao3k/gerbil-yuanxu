;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later
;;;
;;; Lightweight in-memory Source Epoch stat-stamp, racy-clean guard, and
;;; zero-decode byte verification helpers for SourceAdmission invariants.
;;; Build caching and incremental staleness belong exclusively to Gerbil v0.19.1
;;; `:std/make` and `:std/make/cas` (CAS Transparency Invariant).
prelude: :gerbil/core
(import (only-in :std/misc/ports read-all-as-u8vector))
(export +epoch-racy-window+
        epoch-now-seconds
        capture-raw-file-stamp
        capture-raw-dir-stamp
        capture-raw-absent-stamp
        raw-stamp-path
        raw-stamp-racy?
        raw-stamp-current?
        raw-stamps-all-current?
        read-file-bytes-fast
        verify-file-bytes-exact)

;; Gambit's file-info-last-modification-time has 1-second Unix epoch granularity.
;; Mirror Git's "racy-git" invariant: trust stat-only equality strictly when
;; both mtime and ctime are at least 2.0 seconds older than current wall time.
(def +epoch-racy-window+ 2.0)

(def (epoch-now-seconds) => :flonum
  (time->seconds (current-time)))

;; Raw compact stat stamps:
;;   #(file   path dev ino size mtime ctime)
;;   #(dir    path dev ino mtime ctime)
;;   #(absent path)
(def (capture-raw-file-stamp (path : :string))
  (with-catch (lambda (_) #f)
    (lambda ()
      (let ((fi (file-info path #f)))
        (and (eq? (file-info-type fi) 'regular)
             (vector 'file path
                     (file-info-device fi)
                     (file-info-inode fi)
                     (file-info-size fi)
                     (time->seconds (file-info-last-modification-time fi))
                     (time->seconds (file-info-last-change-time fi))))))))

(def (capture-raw-dir-stamp (path : :string))
  (with-catch (lambda (_) #f)
    (lambda ()
      (let ((fi (file-info path #f)))
        (and (eq? (file-info-type fi) 'directory)
             (vector 'dir path
                     (file-info-device fi)
                     (file-info-inode fi)
                     (time->seconds (file-info-last-modification-time fi))
                     (time->seconds (file-info-last-change-time fi))))))))

(def (capture-raw-absent-stamp (path : :string))
  (vector 'absent path))

(def (raw-stamp-path stamp)
  (vector-ref stamp 1))

(def (raw-stamp-racy? stamp (now : :flonum)) => :boolean
  (let ((tag (vector-ref stamp 0)))
    (cond
     ((eq? tag 'file)
      (let ((mtime (vector-ref stamp 5))
            (ctime (vector-ref stamp 6)))
        (if (or (< (- now mtime) +epoch-racy-window+)
                (< (- now ctime) +epoch-racy-window+))
          #t #f)))
     ((eq? tag 'dir)
      (let ((mtime (vector-ref stamp 4))
            (ctime (vector-ref stamp 5)))
        (if (or (< (- now mtime) +epoch-racy-window+)
                (< (- now ctime) +epoch-racy-window+))
          #t #f)))
     (else #f))))

(def (raw-stamp-current? stamp (now : :flonum)) => :boolean
  (let ((tag (vector-ref stamp 0))
        (path (vector-ref stamp 1)))
    (cond
     ((eq? tag 'file)
      (if (raw-stamp-racy? stamp now)
        #f
        (with-catch (lambda (_) #f)
          (lambda ()
            (let ((fi (file-info path #f)))
              (if (and (eq? (file-info-type fi) 'regular)
                       (equal? (file-info-device fi) (vector-ref stamp 2))
                       (equal? (file-info-inode fi) (vector-ref stamp 3))
                       (equal? (file-info-size fi) (vector-ref stamp 4))
                       (let ((mt (time->seconds (file-info-last-modification-time fi)))
                             (ct (time->seconds (file-info-last-change-time fi))))
                         (and (= mt (vector-ref stamp 5))
                              (= ct (vector-ref stamp 6))
                              (>= (- now mt) +epoch-racy-window+)
                              (>= (- now ct) +epoch-racy-window+))))
                #t #f))))))
     ((eq? tag 'dir)
      (if (raw-stamp-racy? stamp now)
        #f
        (with-catch (lambda (_) #f)
          (lambda ()
            (let ((fi (file-info path #f)))
              (if (and (eq? (file-info-type fi) 'directory)
                       (equal? (file-info-device fi) (vector-ref stamp 2))
                       (equal? (file-info-inode fi) (vector-ref stamp 3))
                       (let ((mt (time->seconds (file-info-last-modification-time fi)))
                             (ct (time->seconds (file-info-last-change-time fi))))
                         (and (= mt (vector-ref stamp 4))
                              (= ct (vector-ref stamp 5))
                              (>= (- now mt) +epoch-racy-window+)
                              (>= (- now ct) +epoch-racy-window+))))
                #t #f))))))
     ((eq? tag 'absent)
      (with-catch (lambda (_) #t)
        (lambda ()
          (file-info path #f)
          #f)))
     (else #f))))

(def (raw-stamps-all-current? (stamps : :vector) (now : :flonum)) => :boolean
  (let ((n (vector-length stamps)))
    (let loop ((i 0))
      (cond
       ((fx>= i n) #t)
       ((raw-stamp-current? (vector-ref stamps i) now) (loop (fx+ i 1)))
       (else #f)))))

;; Thread-safe pooled byte scratch for zero-decode disk I/O.
(def +epoch-io-mutex+ (make-mutex 'epoch-io-scratch))
(def +epoch-io-scratch+ (make-u8vector 65536))

(def (call-with-io-scratch (min-size : :fixnum) (action : :procedure))
  (let ((buf #f))
    (dynamic-wind
      (lambda ()
        (mutex-lock! +epoch-io-mutex+)
        (let ((cached +epoch-io-scratch+))
          (if cached
            (begin
              (set! +epoch-io-scratch+ #f)
              (mutex-unlock! +epoch-io-mutex+)
              (set! buf (if (fx>= (u8vector-length cached) min-size)
                          cached
                          (make-u8vector (fxmax min-size 65536)))))
            (begin
              (mutex-unlock! +epoch-io-mutex+)
              (set! buf (make-u8vector (fxmax min-size 65536)))))))
      (lambda () (action buf))
      (lambda ()
        (when buf
          (mutex-lock! +epoch-io-mutex+)
          (when (or (not +epoch-io-scratch+)
                    (fx> (u8vector-length buf) (u8vector-length +epoch-io-scratch+)))
            (set! +epoch-io-scratch+ buf))
          (mutex-unlock! +epoch-io-mutex+))))))

(def (u8vector-prefix-equal? (a : :u8vector) (b : :u8vector) (len : :fixnum)) => :boolean
  (let ()
    (declare (not safe) (fixnum))
    (let loop ((i 0))
      (cond ((fx>= i len) #t)
            ((fx= (##u8vector-ref a i) (##u8vector-ref b i)) (loop (fx+ i 1)))
            (else #f)))))

(def (read-file-bytes-fast (path : :string)) => :u8vector
  (let (res
        (call-with-io-scratch 65536
          (lambda (buf)
            (call-with-input-file path
              (lambda (port)
                (let* ((cap (u8vector-length buf))
                       (n (read-subu8vector buf 0 cap port)))
                  (if (fx< n cap)
                    (subu8vector buf 0 n)
                    (u8vector-concatenate
                      (list (subu8vector buf 0 n) (read-all-as-u8vector port))))))))))
    (using (res : :u8vector)
      res)))

(def (verify-file-bytes-exact (path : :string) (expected-bytes : :u8vector))
  (let* ((expected-len (u8vector-length expected-bytes))
         (need (fx+ expected-len 1)))
    (call-with-io-scratch need
      (lambda (buf)
        (call-with-input-file path
          (lambda (port)
            (let ((count (read-subu8vector buf 0 need port)))
              (if (and (fx= count expected-len)
                       (u8vector-prefix-equal? buf expected-bytes expected-len))
                #t
                (let ((prefix (subu8vector buf 0 count)))
                  (if (fx< count need)
                    prefix
                    (u8vector-concatenate (list prefix (read-all-as-u8vector port)))))))))))))
