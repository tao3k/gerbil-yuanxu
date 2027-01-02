;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later
;;;
;;; In-memory POO Prototypes and MOP single-dispatch generics for Source Epoch:
;;;   - SourceStamp. hierarchy (`FileStamp.`, `DirStamp.`, `AbsentStamp.`)
;;;   - SourceUnit. & SourceEpoch.
;;; Deliberately holds zero disk caches or CAS handles (CAS Transparency Invariant:
;;; `:std/make/cas` is exclusively owned by Gerbil v0.19.1).
(import (runtime: :clan/poo/object)
        (only-in :clan/poo/mop .defgeneric .defmethod)
        :tao3k/yuanxu/module-system/epoch/cache)
(export SourceStamp.
        FileStamp.
        DirStamp.
        AbsentStamp.
        SourceUnit.
        SourceEpoch.
        make-file-stamp
        make-dir-stamp
        make-absent-stamp
        make-source-unit
        make-source-epoch
        stamp-current?
        stamp->raw
        epoch-watch-file!
        epoch-watch-dir!
        epoch-watch-absent!
        epoch-stamps-vector)

;; ── SourceStamp. POO Prototype Hierarchy + MOP Single-Dispatch ──

(.def SourceStamp.
  (path := "")
  (kind := 'absent)
  (raw := #f))

(.def (FileStamp. @ SourceStamp.)
  (kind := 'regular)
  (size := 0)
  (expected-bytes := #f))

(.def (DirStamp. @ SourceStamp.)
  (kind := 'directory))

(.def (AbsentStamp. @ SourceStamp.)
  (kind := 'absent))

(.defgeneric stamp-current? (stamp now))
(.defgeneric stamp->raw (stamp))

(.defmethod (stamp->raw (stamp (prototype SourceStamp.)))
  (.ref stamp 'raw))

(.defmethod (stamp-current? (stamp (prototype SourceStamp.)) now)
  (let ((raw (.ref stamp 'raw)))
    (and raw (raw-stamp-current? raw now))))

(.defmethod (stamp-current? (stamp (prototype FileStamp.)) now)
  (let ((raw (.ref stamp 'raw)))
    (cond
     ((and raw (raw-stamp-current? raw now)) #t)
     ((and raw (u8vector? (.ref stamp 'expected-bytes)))
      (eq? #t (verify-file-bytes-exact (.ref stamp 'path) (.ref stamp 'expected-bytes))))
     (else #f))))

(def (make-file-stamp (path : :string) (expected-bytes #f))
  (let ((raw (capture-raw-file-stamp path)))
    (and raw
         (.o (:: @ FileStamp.)
             (path := path)
             (kind := 'regular)
             (size := (vector-ref raw 4))
             (raw := raw)
             (expected-bytes := expected-bytes)))))

(def (make-dir-stamp (path : :string))
  (let ((raw (capture-raw-dir-stamp path)))
    (and raw
         (.o (:: @ DirStamp.)
             (path := path)
             (kind := 'directory)
             (raw := raw)))))

(def (make-absent-stamp (path : :string))
  (.o (:: @ AbsentStamp.)
      (path := path)
      (kind := 'absent)
      (raw := (capture-raw-absent-stamp path))))

;; ── SourceUnit. & SourceEpoch. POO Prototypes ──

(.def SourceUnit.
  (path := "")
  (text := #f)
  (raw-prelude := #f)
  (resolved-prelude := #f)
  (identity := #f)
  (namespace := #f)
  (header-free? := #t)
  (deps := '())
  (unknown-heads := '())
  (local-import-macro? := #f)
  (dynamic-import? := #f)
  (reexports-imports? := #f)
  (stamp := #f))

(def (make-source-unit path text raw-prelude resolved-prelude identity namespace
                       header-free? deps unknown-heads local-import-macro?
                       dynamic-import? reexports-imports? (stamp #f))
  (.o (:: @ SourceUnit.)
      (path := path)
      (text := text)
      (raw-prelude := raw-prelude)
      (resolved-prelude := resolved-prelude)
      (identity := identity)
      (namespace := namespace)
      (header-free? := header-free?)
      (deps := deps)
      (unknown-heads := unknown-heads)
      (local-import-macro? := local-import-macro?)
      (dynamic-import? := dynamic-import?)
      (reexports-imports? := reexports-imports?)
      (stamp := stamp)))

(.def SourceEpoch.
  (now := 0.0)
  (file-stamps := #f)
  (dir-stamps := #f)
  (absent-stamps := #f))

(def (make-source-epoch)
  (.o (:: @ SourceEpoch.)
      (now := (epoch-now-seconds))
      (file-stamps := (make-hash-table))
      (dir-stamps := (make-hash-table))
      (absent-stamps := (make-hash-table))))

(def (epoch-watch-file! (epoch :~ object?) (path : :string) (raw-stamp #f))
  (let ((tbl (.ref epoch 'file-stamps)))
    (or (hash-get tbl path)
        (let ((st (or raw-stamp (capture-raw-file-stamp path))))
          (when st (hash-put! tbl path st))
          st))))

(def (epoch-watch-dir! (epoch :~ object?) (path : :string))
  (let ((tbl (.ref epoch 'dir-stamps)))
    (or (hash-get tbl path)
        (let ((st (capture-raw-dir-stamp path)))
          (when st (hash-put! tbl path st))
          st))))

(def (epoch-watch-absent! (epoch :~ object?) (path : :string))
  (let ((tbl (.ref epoch 'absent-stamps)))
    (or (hash-get tbl path)
        (let ((st (capture-raw-absent-stamp path)))
          (hash-put! tbl path st)
          st))))

(def (epoch-stamps-vector (epoch :~ object?)) => :vector
  (let ((rows '()))
    (hash-for-each (lambda (_k v) (set! rows (cons v rows))) (.ref epoch 'dir-stamps))
    (hash-for-each (lambda (_k v) (set! rows (cons v rows))) (.ref epoch 'file-stamps))
    (hash-for-each (lambda (_k v) (set! rows (cons v rows))) (.ref epoch 'absent-stamps))
    (list->vector rows)))
