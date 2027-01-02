;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Pure Functional Retroactive Feature Suites (Eager Snapshot vs Lazy
;;; Open-Recursion Fixpoint) built directly on `gerbil-poo`
;;; (`:clan/poo/mop/methods/retroactive`).
;;;
;;; Enforces Yuanxu's default-closed Core Extension Policy over immutable
;;; `OpenGenericSuite.` ecosystems:
;;; - Operations absent from Core `extension-points` are sealed and refuse
;;;   retroactive non-core extensions (`'sealed-suite-operation-forbidden`).
;;; - Closing a suite against an active feature scope statically excludes all
;;;   methods owned by withdrawn or inactive features.
;;; - `close-feature-suite-eager` freezes a snapshot isolated from later
;;;   retroactive extensions; `close-feature-suite-lazy` ties the open-recursion
;;;   fixpoint lazily with call-by-need method factories and Reader-Monad
;;;   dynamic scoping (`call-with-feature-suite`, `invoke-open-feature`).
;;; - Verified in `YuanxuProof.FeatureSystem.RetroactiveSuiteAndContract`.
(import (only-in :std/list/list assq)
        (runtime: :clan/poo/object)
        (prefix-in :clan/poo/mop/methods/protocol proto.)
        (prefix-in :clan/poo/mop/methods/retroactive retro.)
        ./extension)

(export (struct-out feature-suite)
        feature-retro-method
        feature-retro-method-lazy
        new-core-feature-suite
        feature-suite-operations
        feature-suite-extension-policy
        feature-suite-method-owners
        extend-feature-suite
        merge-feature-suites
        close-feature-suite-eager
        close-feature-suite-lazy
        invoke-feature-suite
        feature-suite-ref-op
        feature-suite-applicable-methods
        feature-suite-open-interface
        feature-suite-closed-interface
        call-with-feature-suite
        invoke-open-feature)

(defstruct feature-suite
  ((name :- :symbol)
   (ops :- :list)              ;; immutable alist: ((op-sym . MethodCombination.) ...)
   (extension-points :- :list) ;; immutable alist: ((op-sym . 'open | 'sealed) ...)
   (entries :- :list)          ;; newest-first list of (owner-sym . RetroMethodSpec)
   (suite :- object))          ;; underlying OpenGenericSuite.
  final: #t transparent: #t)

(def feature-retro-method retro.retro-method)
(def feature-retro-method-lazy retro.retro-method-lazy)

(def (coerce-suite-op-spec (suite-name : :symbol) spec)
  (cond
    ((symbol? spec) (cons spec proto.StandardCombination.))
    ((and (pair? spec) (symbol? (car spec)) (proto.method-combination? (cdr spec)))
     (cons (car spec) (cdr spec)))
    (else
     (raise (FeatureExtensionError
              "Invalid feature suite operation spec; expected symbol or (symbol . MethodCombination)"
              code: 'invalid-suite-op-spec where: 'new-core-feature-suite
              irritants: (list suite-name spec))))))

(def (normalize-suite-extension-points (suite-name : :symbol) (ops : :list) (points : :list))
  => :list
  (map (lambda (ep)
         (let-values (((op-sym pol)
                       (cond
                         ((symbol? ep) (values ep 'open))
                         ((and (pair? ep) (symbol? (car ep)) (memq (cdr ep) '(open sealed)))
                          (values (car ep) (cdr ep)))
                         (else
                          (raise (FeatureExtensionError
                                   "Invalid feature suite extension-point policy; expected symbol or (symbol . open|sealed)"
                                   code: 'invalid-suite-policy where: 'new-core-feature-suite
                                   irritants: (list suite-name ep)))))))
           (unless (assq op-sym ops)
             (raise (FeatureExtensionError
                      "Feature suite extension-point targets undeclared Core operation"
                      code: 'undeclared-suite-extension-point where: 'new-core-feature-suite
                      irritants: (list suite-name op-sym))))
           (cons op-sym pol)))
       points))

(def (lookup-suite-policy (points : :list) (op-name : :symbol)) => :symbol
  (let (entry (assq op-name points))
    (if (and entry (eq? (cdr entry) 'open)) 'open 'sealed)))

(def (feature-suite-operations (fs : feature-suite)) => :list
  (map car fs.ops))

(def (feature-suite-extension-policy (fs : feature-suite) (op-name : :symbol)) => :symbol
  (lookup-suite-policy fs.extension-points op-name))

(def (feature-suite-method-owners (fs : feature-suite)) => :list
  (map car (reverse fs.entries)))

(def (new-core-feature-suite (name : :symbol)
                             (op-specs : :list)
                             (core-methods : :list := '())
                             extension-points: (extension-points '()))
  => feature-suite
  (def ops (map (lambda (sp) (coerce-suite-op-spec name sp)) op-specs))
  (def norm-points (normalize-suite-extension-points name ops extension-points))
  (for-each
    (lambda (m)
      (unless (retro.retro-method-spec? m)
        (raise (FeatureExtensionError
                 "Core feature suite method must be a RetroMethodSpec"
                 code: 'invalid-suite-method where: 'new-core-feature-suite
                 irritants: (list name m))))
      (unless (assq (retro.retro-method-op m) ops)
        (raise (FeatureExtensionError
                 "Core feature suite method targets undeclared operation"
                 code: 'undeclared-suite-operation where: 'new-core-feature-suite
                 irritants: (list name (retro.retro-method-op m))))))
    core-methods)
  (def open-suite (retro.make-open-suite name ops core-methods))
  (def entries (reverse (map (lambda (m) (cons 'core m)) core-methods)))
  (make-feature-suite name ops norm-points entries open-suite))

(def (extend-feature-suite (fs : feature-suite)
                           (owner : :symbol)
                           (op-name : :symbol)
                           (specializer : :procedure)
                           (handler : :procedure)
                           rank: (rank 0)
                           qualifier: (qualifier 'item)
                           lazy?: (lazy? #f)
                           tag: (tag #f))
  => feature-suite
  (unless (assq op-name fs.ops)
    (raise (FeatureExtensionError
             "Cannot retroactively extend undeclared feature suite operation"
             code: 'undeclared-suite-operation where: 'extend-feature-suite
             irritants: (list fs.name op-name owner))))
  (unless (or (eq? owner 'core)
              (eq? (lookup-suite-policy fs.extension-points op-name) 'open))
    (raise (FeatureExtensionError
             "Cannot retroactively extend sealed Core suite operation"
             code: 'sealed-suite-operation-forbidden where: 'extend-feature-suite
             irritants: (list fs.name op-name owner))))
  (def spec
    (if lazy?
      (retro.retro-method-lazy op-name specializer handler
        rank: rank qualifier: qualifier tag: tag)
      (retro.retro-method op-name specializer handler
        rank: rank qualifier: qualifier tag: tag)))
  (def next-open (retro.suite-extend fs.suite spec))
  (make-feature-suite
    fs.name fs.ops fs.extension-points (cons (cons owner spec) fs.entries) next-open))

(def (merge-feature-suites (base : feature-suite)
                           (ext : feature-suite)
                           name: (name #f))
  => feature-suite
  ;; Reject any non-core method in `ext` that targets an op sealed in `base`.
  (for-each
    (lambda (entry)
      (let ((owner (car entry))
            (op-name (retro.retro-method-op (cdr entry))))
        (when (and (not (eq? owner 'core))
                   (assq op-name base.ops)
                   (not (eq? (lookup-suite-policy base.extension-points op-name) 'open)))
          (raise (FeatureExtensionError
                   "Merged feature suite attempts to extend sealed Core operation"
                   code: 'sealed-suite-operation-forbidden where: 'merge-feature-suites
                   irritants: (list base.name ext.name op-name owner))))))
    ext.entries)
  (def merged-ops
    (let* ((updated (map (lambda (be)
                           (let (ee (assq (car be) ext.ops))
                             (if ee ee be)))
                         base.ops))
           (added (filter (lambda (ee) (not (assq (car ee) base.ops))) ext.ops)))
      (append updated added)))
  ;; Conservative policy intersection: shared ops remain `'open` iff both suites allow `'open`.
  (def merged-points
    (let loop ((ops merged-ops) (acc '()))
      (if (null? ops)
        (reverse acc)
        (let* ((op-name (caar ops))
               (in-base? (and (assq op-name base.ops) #t))
               (in-ext? (and (assq op-name ext.ops) #t))
               (open?
                (cond
                  ((and in-base? in-ext?)
                   (and (eq? (lookup-suite-policy base.extension-points op-name) 'open)
                        (eq? (lookup-suite-policy ext.extension-points op-name) 'open)))
                  (in-base? (eq? (lookup-suite-policy base.extension-points op-name) 'open))
                  (else (eq? (lookup-suite-policy ext.extension-points op-name) 'open)))))
          (loop (cdr ops) (if open? (cons (cons op-name 'open) acc) acc))))))
  (def merged-entries (append ext.entries base.entries))
  (def merged-name (or name ext.name))
  (def merged-open (retro.suite-merge base.suite ext.suite name: merged-name))
  (make-feature-suite merged-name merged-ops merged-points merged-entries merged-open))

(def (scoped-open-suite (fs : feature-suite) (scope : object))
  (def active-specs
    (let loop ((rest (reverse fs.entries)) (acc '()))
      (if (null? rest)
        (reverse acc)
        (let* ((entry (car rest))
               (owner (car entry))
               (spec (cdr entry)))
          (if (or (eq? owner 'core) (active? scope owner))
            (loop (cdr rest) (cons spec acc))
            (loop (cdr rest) acc))))))
  (retro.make-open-suite fs.name fs.ops active-specs))

(def (close-feature-suite-eager (fs : feature-suite) (scope : object))
  (retro.suite-close-eager (scoped-open-suite fs scope)))

(def (close-feature-suite-lazy (fs : feature-suite) (scope : object))
  (retro.suite-close-lazy (scoped-open-suite fs scope)))

(def invoke-feature-suite retro.suite-invoke)
(def feature-suite-ref-op retro.suite-ref-op)
(def feature-suite-applicable-methods retro.suite-applicable-methods)

(def (feature-suite-open-interface (fs : feature-suite))
  (retro.poo-open-suite-of fs.suite))

(def feature-suite-closed-interface retro.poo-closed-suite-of)
(def call-with-feature-suite retro.call-with-suite)
(def invoke-open-feature retro.open-invoke)
