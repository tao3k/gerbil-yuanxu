;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Orthogonal Feature Protocols & Subjective Profile Dispatch built directly
;;; on `gerbil-poo` (`:clan/poo/mop/methods/orthogonal` & `:clan/poo/mop/methods/subjective`).
;;;
;;; Implements the Lean 4 verified invariants in
;;; `YuanxuProof.FeatureSystem.SealedScopeBridge`:
;;; - Orthogonal protocol attachment leaves Core's sealed slot map untouched.
;;; - Protocol operations owned by withdrawn/inactive features refuse fail-closed
;;;   (`inactive-feature-protocol`).
;;; - Subjective Profile dispatch is pure functional (zero global mutable state),
;;;   falls back to Core's baseline handler, and restores ambient profiles on exit.
(import (only-in :std/list/list make-list assq)
        (runtime: :clan/poo/object)
        (only-in :clan/poo/type Any)
        (prefix-in :clan/poo/mop/methods/combination comb.)
        (prefix-in :clan/poo/mop/methods/dispatch disp.)
        (prefix-in :clan/poo/mop/methods/orthogonal ortho.)
        (prefix-in :clan/poo/mop/methods/subjective subj.)
        ./extension)

(export (struct-out feature-protocol)
        new-feature-protocol
        extend-feature-protocol
        feature-protocol-owner
        invoke-feature-protocol
        (struct-out profile-dispatch)
        new-profile-dispatch
        register-profile-handler
        call-in-profile
        run-with-profile-dispatch
        with-profile
        dispatch-in-profile)

;;; Shared POO prototype precedence extractors

(def (poo-identity-tag value) => :symbol
  (if (not (object? value))
    'any
    (let ((pid (and (.slot? value 'profile-id) (.ref value 'profile-id))))
      (if (symbol? pid)
        pid
        (let ((ident (and (.slot? value 'identity) (.ref value 'identity))))
          (if (symbol? ident)
            ident
            (let ((tag (and (.slot? value 'tag) (.ref value 'tag))))
              (if (symbol? tag) tag 'any))))))))

(def (single-object-precedence value) => :list
  (if (object? value)
    (disp.prototype-precedence value poo-identity-tag)
    '()))

(def (args-object-precedence (args : :list)) => :list
  (map single-object-precedence args))

(def (coerce-specializer spec)
  (cond
    ((eq? spec 'any) disp.any)
    ((symbol? spec) (disp.prototype spec))
    (else spec)))

;;; Orthogonal Feature Protocols (Zero Core Slot Mutation)

(defstruct feature-protocol
  ((name :- :symbol)
   (protocol :- object)
   (owners :- :list))
  final: #t transparent: #t)

(def (coerce-op-spec spec)
  (cond
    ((ortho.protocol-operation? spec) spec)
    ((and (pair? spec) (symbol? (car spec)) (pair? (cdr spec)) (fixnum? (cadr spec)))
     (let ((op-name (car spec)) (arity (cadr spec)))
       (ortho.protocol-operation op-name (make-list arity Any) Any args-object-precedence)))
    (else
     (raise (FeatureExtensionError
              "Invalid feature protocol operation spec; expected (name arity) or ProtocolOperation"
              code: 'invalid-protocol-spec where: 'make-feature-protocol irritants: (list spec))))))

(def (new-feature-protocol (name : :symbol) (op-specs : :list)) => feature-protocol
  (def ops (map coerce-op-spec op-specs))
  (make-feature-protocol name (ortho.make-protocol name ops) '()))

(def (feature-protocol-owner (fp : feature-protocol) (op-name : :symbol))
  (let (entry (assq op-name fp.owners))
    (and entry (cdr entry))))

(def (set-owner-alist (owners : :list) (op-name : :symbol) (owner : :symbol)) => :list
  (cond
    ((null? owners) (list (cons op-name owner)))
    ((eq? (caar owners) op-name) (cons (cons op-name owner) (cdr owners)))
    (else (cons (car owners) (set-owner-alist (cdr owners) op-name owner)))))

(def (extend-feature-protocol (fp : feature-protocol)
                              (owner : :symbol)
                              (op-name : :symbol)
                              (specializers : :list)
                              (handler : :procedure)
                              with-next?: (with-next? #f))
  => feature-protocol
  (def path (map coerce-specializer specializers))
  (def contrib
    (if with-next?
      (comb.primary handler)
      (comb.primary (lambda (_next . args) (apply handler args)))))
  (def existing-owner (feature-protocol-owner fp op-name))
  (when (and existing-owner (not (eq? existing-owner owner)) (not (eq? existing-owner 'core)))
    (raise (FeatureExtensionError
             "Protocol operation already owned by another feature"
             code: 'protocol-owner-conflict where: 'extend-feature-protocol
             irritants: (list fp.name op-name existing-owner owner))))
  (def next-proto (ortho.protocol-extend fp.protocol op-name path contrib))
  (def next-owners
    (if (and existing-owner (not (eq? existing-owner 'core)))
      fp.owners
      (set-owner-alist fp.owners op-name owner)))
  (make-feature-protocol fp.name next-proto next-owners))

(def (invoke-feature-protocol (fp : feature-protocol) (scope : object) (op-name : :symbol) . args)
  (def owner (feature-protocol-owner fp op-name))
  (when (and owner (not (eq? owner 'core)) (not (active? scope owner)))
    (raise (FeatureExtensionError
             "Cannot invoke orthogonal protocol operation owned by inactive or withdrawn feature"
             code: 'inactive-feature-protocol where: 'invoke-feature-protocol
             irritants: (list fp.name op-name owner))))
  (apply ortho.protocol-invoke fp.protocol op-name args))

;;; Pure Functional Subjective Profile Dispatch (`with-subject`)

(defstruct profile-dispatch
  ((name :- :symbol)
   (arity :- :fixnum)
   (generic :- object))
  final: #t transparent: #t)

(def (new-profile-dispatch (name : :symbol) (arity : :fixnum) (core-handler : :procedure))
  => profile-dispatch
  (def base-generic
    (subj.prepared-subjective-standard
      'first Any (make-list arity Any) Any
      single-object-precedence args-object-precedence))
  (def with-core
    (subj.subjective-register
      base-generic
      disp.any
      (make-list arity disp.any)
      (comb.primary (lambda (_next _subject . args) (apply core-handler args)))))
  (make-profile-dispatch name arity with-core))

(def (register-profile-handler (pd : profile-dispatch)
                               (profile-tag : :symbol)
                               (handler : :procedure)
                               specializers: (specializers #f)
                               with-next?: (with-next? #f))
  => profile-dispatch
  (def arg-specs
    (if specializers
      (map coerce-specializer specializers)
      (make-list pd.arity disp.any)))
  (def contrib
    (if with-next?
      (comb.primary handler)
      (comb.primary (lambda (_next _subject . args) (apply handler args)))))
  (def next-generic
    (subj.subjective-register pd.generic (disp.prototype profile-tag) arg-specs contrib))
  (make-profile-dispatch pd.name pd.arity next-generic))

(def (call-in-profile (pd : profile-dispatch) (profile-subject : object) . args)
  (let-values (((result _updated) (apply subj.subjective-call pd.generic profile-subject args)))
    result))

(def (run-with-profile-dispatch (pd : profile-dispatch)
                                (profile-subject : object)
                                (thunk : :procedure))
  (let-values (((result updated-generic)
                (subj.subjective-run thunk profile-subject pd.generic)))
    (values result (make-profile-dispatch pd.name pd.arity updated-generic))))

(def (with-profile (profile-subject : object) (thunk : :procedure))
  (subj.with-subject profile-subject thunk))

(def (dispatch-in-profile . args)
  (apply subj.scope-call args))
