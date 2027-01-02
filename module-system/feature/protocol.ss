;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Orthogonal Feature Protocols, Static Witness Method Dictionaries, and
;;; Unified Subjective Specializer Profile Dispatch built directly on
;;; `gerbil-poo` (`:clan/poo/mop/methods/{orthogonal,dictionaries,specializers}`).
;;;
;;; Implements the Lean 4 verified invariants in
;;; `YuanxuProof.FeatureSystem.SealedScopeBridge` and
;;; `YuanxuProof.FeatureSystem.FamilyAndDictionary`:
;;; - Orthogonal protocol attachment leaves Core's sealed slot map untouched.
;;; - Protocol operations owned by withdrawn/inactive features refuse fail-closed
;;;   (`inactive-feature-protocol`) and are excluded from static witness
;;;   `MethodDictionary` extraction (`feature-protocol->dictionary`).
;;; - Static witness extraction produces sealed dictionaries with exact semantic
;;;   parity against dynamic `invoke-feature-protocol`.
;;; - Subjective Profile dispatch unifies profile precedence with EQL and
;;;   predicate specializers (`SubjectiveSpecializerGeneric.`) and compositional
;;;   `MethodCombination.` combinators, with pure functional ambient restoration
;;;   and deterministic Core fallback.
(import (only-in :std/list/list make-list assq)
        (runtime: :clan/poo/object)
        (only-in :clan/poo/type Any)
        (prefix-in :clan/poo/mop/methods/combination comb.)
        (prefix-in :clan/poo/mop/methods/protocol proto.)
        (prefix-in :clan/poo/mop/methods/dispatch disp.)
        (prefix-in :clan/poo/mop/methods/orthogonal ortho.)
        (prefix-in :clan/poo/mop/methods/specializers spec.)
        (prefix-in :clan/poo/mop/methods/dictionaries dict.)
        ./extension)

(export (struct-out feature-protocol)
        new-feature-protocol
        extend-feature-protocol
        feature-protocol-owner
        invoke-feature-protocol
        feature-protocol->dictionary
        feature-dictionary-interface
        feature-dictionary-operations
        feature-dictionary-has?
        feature-dictionary-sealed?
        feature-dictionary-call
        feature-dictionary-specialize
        call-with-feature-dictionary
        feature-dict-invoke
        any-specializer
        prototype-specializer
        eql-specializer
        predicate-specializer
        and-specializer
        filter-combination
        around-combination
        guard-combination
        fallback-combination
        map-result-combination
        compose-combination-transformers
        (struct-out profile-dispatch)
        new-profile-dispatch
        register-profile-handler
        call-in-profile
        profile-dispatch->dictionary
        run-with-profile-dispatch
        with-profile
        dispatch-in-profile)

;;; Shared POO prototype precedence extractors & specializer constructors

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

(def (coerce-dispatch-specializer spec)
  (cond
    ((eq? spec 'any) disp.any)
    ((symbol? spec) (disp.prototype spec))
    (else spec)))

(def (coerce-profile-specializer spec)
  (cond
    ((spec.specializer? spec) spec)
    ((eq? spec 'any) spec.AnySpec)
    ((symbol? spec) (spec.prototype-specializer spec))
    (else (spec.coerce-specializer spec))))

(def any-specializer spec.any-specializer)
(def prototype-specializer spec.prototype-specializer)
(def eql-specializer spec.eql-specializer)
(def predicate-specializer spec.predicate-specializer)
(def and-specializer spec.and-spec)

(def filter-combination dict.filter-combination)
(def around-combination dict.around-combination)
(def guard-combination dict.guard-combination)
(def fallback-combination dict.fallback-combination)
(def map-result-combination dict.map-result-combination)
(def compose-combination-transformers dict.compose-combination-transformers)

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
              code: 'invalid-protocol-spec where: 'new-feature-protocol irritants: (list spec))))))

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
  (def path (map coerce-dispatch-specializer specializers))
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

(def (operation-active-in-scope? (fp : feature-protocol) (scope : object) (op-name : :symbol))
  => :boolean
  (def owner (feature-protocol-owner fp op-name))
  (if (or (not owner) (eq? owner 'core) (active? scope owner)) #t #f))

(def (invoke-feature-protocol (fp : feature-protocol) (scope : object) (op-name : :symbol) . args)
  (def owner (feature-protocol-owner fp op-name))
  (when (and owner (not (eq? owner 'core)) (not (active? scope owner)))
    (raise (FeatureExtensionError
             "Cannot invoke orthogonal protocol operation owned by inactive or withdrawn feature"
             code: 'inactive-feature-protocol where: 'invoke-feature-protocol
             irritants: (list fp.name op-name owner))))
  (apply ortho.protocol-invoke fp.protocol op-name args))

;;; Static Witness Extraction (`MethodDictionary.` + `PooMethodDictionary`)

(def (feature-protocol->dictionary (fp : feature-protocol) (scope : object) shape-or-alist)
  (def full-dict
    (dict.protocol->dictionary fp.protocol shape-or-alist
      sealed?: #f allow-partial?: #t))
  (def active-entries
    (let loop ((ops (dict.dictionary-operations full-dict)) (acc '()))
      (if (null? ops)
        (reverse acc)
        (let ((op-name (car ops)))
          (if (operation-active-in-scope? fp scope op-name)
            (loop (cdr ops)
                  (cons (cons op-name (dict.dictionary-lookup full-dict op-name)) acc))
            (loop (cdr ops) acc))))))
  (dict.make-method-dictionary fp.name active-entries sealed?: #t))

(def feature-dictionary-interface dict.poo-dictionary-of)
(def feature-dictionary-operations dict.dictionary-operations)
(def feature-dictionary-has? dict.dictionary-has?)
(def feature-dictionary-sealed? dict.dictionary-sealed?)
(def feature-dictionary-call dict.dictionary-call)
(def feature-dictionary-specialize dict.dictionary-specialize)
(def call-with-feature-dictionary dict.call-with-dictionary)
(def feature-dict-invoke dict.dict-invoke)

;;; Unified Subjective Specializer Profile Dispatch (`SubjectiveSpecializerGeneric.`)

(def current-profile-dispatch (make-parameter #f))
(def current-profile-subject (make-parameter #f))

(defstruct profile-dispatch
  ((name :- :symbol)
   (arity :- :fixnum)
   (generic :- object))
  final: #t transparent: #t)

(def (new-profile-dispatch (name : :symbol) (arity : :fixnum) (core-handler : :procedure)
                           priority: (priority 'first)
                           combination: (combination proto.StandardCombination.))
  => profile-dispatch
  (def base-generic
    (dict.make-subjective-specializer-generic
      priority Any (make-list arity Any) Any
      single-object-precedence args-object-precedence
      combination: combination))
  (def with-core
    (dict.subjective-specializer-register
      base-generic
      spec.AnySpec
      (make-list arity spec.AnySpec)
      (comb.primary (lambda (_next _subject . args) (apply core-handler args)))))
  (make-profile-dispatch name arity with-core))

(def (register-profile-handler (pd : profile-dispatch)
                               profile-spec
                               (handler : :procedure)
                               specializers: (specializers #f)
                               with-next?: (with-next? #f))
  => profile-dispatch
  (def subj-spec (coerce-profile-specializer profile-spec))
  (def arg-specs
    (if specializers
      (map coerce-profile-specializer specializers)
      (make-list pd.arity spec.AnySpec)))
  (def contrib
    (if with-next?
      (comb.primary handler)
      (comb.primary (lambda (_next _subject . args) (apply handler args)))))
  (def next-generic
    (dict.subjective-specializer-register pd.generic subj-spec arg-specs contrib))
  (make-profile-dispatch pd.name pd.arity next-generic))

(def (call-in-profile (pd : profile-dispatch) (profile-subject : object) . args)
  (let-values (((result _updated)
                (apply dict.subjective-specializer-call pd.generic profile-subject args)))
    result))

(def (profile-dispatch->dictionary (pd : profile-dispatch)
                                   (profile-shape : :list)
                                   (arg-shapes : :list))
  (dict.specializer-generic->dictionary
    pd.name
    (.@ pd.generic underlying)
    (cons profile-shape arg-shapes)
    protocol-name: pd.name
    sealed?: #t))

(def (run-with-profile-dispatch (pd : profile-dispatch)
                                (profile-subject : object)
                                (thunk : :procedure))
  (def box-pd (box pd))
  (def result
    (parameterize ((current-profile-dispatch box-pd)
                   (current-profile-subject profile-subject))
      (thunk)))
  (values result (unbox box-pd)))

(def (with-profile (profile-subject : object) (thunk : :procedure))
  (parameterize ((current-profile-subject profile-subject))
    (thunk)))

(def (dispatch-in-profile . args)
  (def box-pd (current-profile-dispatch))
  (def subj (current-profile-subject))
  (unless (and box-pd subj)
    (raise (FeatureExtensionError
             "dispatch-in-profile called outside run-with-profile-dispatch scope"
             code: 'missing-profile-dispatch-scope where: 'dispatch-in-profile
             irritants: args)))
  (def pd (unbox box-pd))
  (using (pd :- profile-dispatch)
    (let-values (((result updated-generic)
                  (apply dict.subjective-specializer-call pd.generic subj args)))
      (unless (eq? updated-generic pd.generic)
        (set-box! box-pd (make-profile-dispatch pd.name pd.arity updated-generic)))
      result)))
