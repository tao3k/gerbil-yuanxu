;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later
prelude: :gerbil/core
(export program-activation-form)

;; Reuse Gerbil's official loader registry, synchronization, and
;; `set-fetch-library-module!` hook. Never overwrite `load-module` or
;; `__load-module`: in Gerbil v0.19.1, compiled callers invoke them via
;; fixed-entry `##fast-call` against the compiled runtime ABI.
(def (program-activation-form (linked : :list) (aliases : :list))
  `(let ((original-fetch __fetch-library-module) (linked ',linked) (aliases ',aliases))
     (define (record-aliases! canonical state)
       (hash-put! __modules canonical state)
       (for-each
         (lambda (pair)
           (when (equal? (cdr pair) canonical)
             (hash-put! __modules (car pair) state)))
         aliases))
     (define (complete! canonical state)
       (mutex-lock! __load-mx)
       (record-aliases! canonical state)
       (when (and (string? state) (not (hash-get __load-order canonical)))
         (hash-put! __load-order canonical __load-order-next)
         (set! __load-order-next (+ __load-order-next 1)))
       (condition-variable-broadcast! __load-cv)
       (mutex-unlock! __load-mx)
       #t)
     (define (activate entry canonical)
       (mutex-lock! __load-mx)
       (let ((state (hash-get __modules canonical)))
         (cond
           ((or (eq? state 'builtin) (string? state))
            (record-aliases! canonical state)
            (mutex-unlock! __load-mx)
            #t)
           ((eq? state 'loading)
            (mutex-unlock! __load-mx __load-cv)
            (activate entry canonical))
           ((and (pair? state) (eq? (car state) 'error))
            (record-aliases! canonical state)
            (mutex-unlock! __load-mx)
            #t)
           (state
            (mutex-unlock! __load-mx)
            (error "unexpected program activation state" canonical state))
           (else
            (record-aliases! canonical 'loading)
            (mutex-unlock! __load-mx)
            (with-catch
              (lambda (failure)
                (complete! canonical (list 'error failure)))
              (lambda ()
                (for-each load-module (cadddr entry))
                (when (cadr entry) (##load-module (cadr entry)))
                (complete! canonical (caddr entry))))))))
     (set-fetch-library-module!
       (lambda (module expander?)
         (if expander?
           (and original-fetch (original-fetch module expander?))
           (let* ((alias (assoc module aliases))
                  (entry (or (assoc module linked)
                             (and alias (assoc (cdr alias) linked)))))
             ;; Both Gerbil spellings share initialization and its outcome.
             (if entry
               (activate entry (car entry))
               (and original-fetch (original-fetch module expander?)))))))))
