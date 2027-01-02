;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Inspectable, Rewritable, & Multi-Stage Feature Effective Plans built
;;; directly on `gerbil-poo` (`:clan/poo/mop/methods/plan`).
;;;
;;; Enforces Yuanxu's default-closed Core Extension Policy over reified
;;; `EffectivePlan` ASTs:
;;; - Core operations default to `'sealed`; non-core contributions targeting a
;;;   sealed operation fail closed (`'sealed-feature-plan-forbidden`).
;;; - Lowering against an active feature scope statically excludes all
;;;   contributions owned by withdrawn or inactive features.
;;; - Static feature-flag guards (`feature-flag-guard-plan`) fold away inactive
;;;   branches at profile-assembly time via algebraic `plan-optimize`.
;;; - Structured audit records (`feature-plan-audit-record`) expose raw vs
;;;   optimized S-expression explanations and metrics for human & LLM auditing.
;;; - Non-intrusive phase instrumentation (`instrument-feature-plan`) records
;;;   phase entry/exit without altering Core values or mutating Core slots.
;;; - Verified in `YuanxuProof.FeatureSystem.EffectivePlanSoundness`.
(import (only-in :std/list/list filter)
        (runtime: :clan/poo/object)
        (prefix-in :clan/poo/mop/methods/combination comb.)
        (prefix-in :clan/poo/mop/methods/protocol proto.)
        (prefix-in :clan/poo/mop/methods/plan plan.)
        ./extension)

(export (struct-out feature-plan-contribution)
        (struct-out feature-operation-plan)
        effective-plan?
        feature-plan-interface
        new-core-feature-operation-plan
        extend-feature-operation-plan
        feature-operation-plan-active-owners
        feature-operation-plan-excluded-owners
        lower-feature-operation-plan
        feature-flag-guard-plan
        optimize-feature-plan
        explain-feature-plan
        feature-plan-audit-record
        instrument-feature-plan
        rewrite-feature-plan
        compile-feature-plan
        execute-feature-plan
        make-feature-plan-combination
        with-feature-plan-rewrite
        feature-plan-node-count
        feature-plan-method-count
        feature-plan-has-around?
        feature-plan-has-guards?
        feature-plan-pure-constant?
        feature-plan-const
        feature-plan-call
        feature-plan-bracket
        feature-plan-chain
        feature-plan-map-result
        feature-plan-error)

;;; Sealed domain value carriers

(defstruct feature-plan-contribution
  ((owner :- :symbol)
   (contribution :- object)
   (qualifier :- :symbol))
  final: #t transparent: #t)

(defstruct feature-operation-plan
  ((name :- :symbol)
   (extension-policy :- :symbol)
   (combination :- object)
   (contributions :- :list))
  final: #t transparent: #t)

(def effective-plan? plan.effective-plan?)
(def feature-plan-interface plan.poo-plan-of)
(def optimize-feature-plan plan.plan-optimize)
(def explain-feature-plan plan.plan-explain)
(def instrument-feature-plan plan.plan-instrument)
(def rewrite-feature-plan plan.plan-rewrite)
(def compile-feature-plan plan.plan-compile)
(def execute-feature-plan plan.plan-execute)
(def feature-plan-node-count plan.plan-node-count)
(def feature-plan-method-count plan.plan-method-count)
(def feature-plan-has-around? plan.plan-has-around?)
(def feature-plan-has-guards? plan.plan-has-guards?)
(def feature-plan-pure-constant? plan.plan-pure-constant?)
(def feature-plan-const plan.plan-const)
(def feature-plan-call plan.make-call-plan)
(def feature-plan-bracket plan.make-bracket-plan)
(def feature-plan-chain plan.make-chain-plan)
(def feature-plan-map-result plan.make-map-result-plan)
(def feature-plan-error plan.make-error-plan)

(defrule (with-feature-plan-rewrite (pass ...) body ...)
  (plan.with-plan-rewrite (pass ...) body ...))

;;; Core Policy-Guarded Feature Operation Plan Construction

(def (coerce-plan-contribution (where : :symbol) (op-name : :symbol) (owner : :symbol)
                               (qualifier : :symbol) handler)
  => feature-plan-contribution
  (def contrib
    (cond
      ((object? handler) handler)
      ((procedure? handler)
       (case qualifier
         ((primary) (comb.primary handler))
         ((before) (comb.before handler))
         ((after) (comb.after handler))
         ((around) (comb.around handler))
         (else (comb.contribution qualifier handler))))
      (else
       (raise (FeatureExtensionError
                "Feature plan contribution must be a procedure or POO Contribution"
                code: 'invalid-feature-plan-contribution where: where
                irritants: (list op-name owner qualifier handler))))))
  (make-feature-plan-contribution owner contrib qualifier))

(def (new-core-feature-operation-plan (name : :symbol)
                                      core-handler
                                      extension-policy: (extension-policy 'sealed)
                                      combination: (combination proto.StandardCombination.)
                                      qualifier: (qualifier 'primary))
  => feature-operation-plan
  (unless (memq extension-policy '(open sealed))
    (raise (FeatureExtensionError
             "Feature operation plan extension-policy must be 'open or 'sealed"
             code: 'invalid-feature-plan-policy where: 'new-core-feature-operation-plan
             irritants: (list name extension-policy))))
  (unless (proto.method-combination? combination)
    (raise (FeatureExtensionError
             "Feature operation plan combination must be a POO MethodCombination"
             code: 'invalid-feature-plan-combination where: 'new-core-feature-operation-plan
             irritants: (list name combination))))
  (def core-entries
    (if core-handler
      (list (coerce-plan-contribution 'new-core-feature-operation-plan name 'core qualifier core-handler))
      '()))
  (make-feature-operation-plan name extension-policy combination core-entries))

(def (extend-feature-operation-plan (fop : feature-operation-plan)
                                    (owner : :symbol)
                                    handler
                                    qualifier: (qualifier 'primary))
  => feature-operation-plan
  (unless (or (eq? owner 'core) (eq? fop.extension-policy 'open))
    (raise (FeatureExtensionError
             "Cannot extend sealed Core operation in Feature EffectivePlan"
             code: 'sealed-feature-plan-forbidden where: 'extend-feature-operation-plan
             irritants: (list fop.name owner qualifier))))
  (def entry
    (coerce-plan-contribution 'extend-feature-operation-plan fop.name owner qualifier handler))
  ;; More specific feature extensions prepend before less specific baseline entries.
  (make-feature-operation-plan
    fop.name fop.extension-policy fop.combination (cons entry fop.contributions)))

;;; Scope Filtering & Lowering to `EffectivePlan` IR

(def (contribution-active-in-scope? (entry : feature-plan-contribution) (scope : object)) => :boolean
  (if (or (eq? entry.owner 'core) (active? scope entry.owner)) #t #f))

(def (feature-operation-plan-active-owners (fop : feature-operation-plan) (scope : object)) => :list
  (map feature-plan-contribution-owner
       (filter (lambda (e) (contribution-active-in-scope? e scope)) fop.contributions)))

(def (feature-operation-plan-excluded-owners (fop : feature-operation-plan) (scope : object)) => :list
  (map feature-plan-contribution-owner
       (filter (lambda (e) (not (contribution-active-in-scope? e scope))) fop.contributions)))

(def (lower-feature-operation-plan (fop : feature-operation-plan)
                                   (scope : object)
                                   optimize?: (optimize? #t)
                                   simula-order?: (simula-order? #f)
                                   terminal: (terminal #f))
  (def active-entries
    (filter (lambda (e) (contribution-active-in-scope? e scope)) fop.contributions))
  (def raw-contribs (map feature-plan-contribution-contribution active-entries))
  (def raw-plan
    (if simula-order?
      (if terminal
        (plan.standard->simula-plan raw-contribs terminal: terminal)
        (plan.standard->simula-plan raw-contribs))
      (plan.combination->plan fop.combination raw-contribs)))
  (if optimize?
    (plan.plan-optimize raw-plan)
    raw-plan))

;;; Static Profile-Time Feature-Flag Guard Specialization

(def (feature-flag-guard-plan (flag : :symbol)
                              then-plan
                              else-plan
                              scope: (scope #f)
                              optimize?: (optimize? #t))
  (unless (and (plan.effective-plan? then-plan) (plan.effective-plan? else-plan))
    (raise (FeatureExtensionError
             "feature-flag-guard-plan branches must be EffectivePlan nodes"
             code: 'invalid-feature-plan-branch where: 'feature-flag-guard-plan
             irritants: (list flag then-plan else-plan))))
  (def guarded
    (if (object? scope)
      (if (active? scope flag)
        (plan.plan-guard-true then-plan else-plan label: flag)
        (plan.plan-guard-false then-plan else-plan label: flag))
      (plan.make-guard-plan
        (lambda (first-arg . _rest) (active? first-arg flag))
        then-plan
        else-plan
        const: 'unknown
        label: flag)))
  (if optimize?
    (plan.plan-optimize guarded)
    guarded))

;;; Structured Plan Audit Record (Human + LLM Inspectable)

(def (feature-plan-audit-record (fop : feature-operation-plan)
                                (scope : object)
                                simula-order?: (simula-order? #f))
  (def raw-plan (lower-feature-operation-plan fop scope optimize?: #f simula-order?: simula-order?))
  (def opt-plan (plan.plan-optimize raw-plan))
  (.o (kind := 'feature-plan-audit)
      (operation := fop.name)
      (extension-policy := fop.extension-policy)
      (active-owners := (feature-operation-plan-active-owners fop scope))
      (excluded-owners := (feature-operation-plan-excluded-owners fop scope))
      (raw-node-count := (plan.plan-node-count raw-plan))
      (optimized-node-count := (plan.plan-node-count opt-plan))
      (method-count := (plan.plan-method-count opt-plan))
      (has-around? := (plan.plan-has-around? opt-plan))
      (has-guards? := (plan.plan-has-guards? opt-plan))
      (raw-plan := (plan.plan-explain raw-plan))
      (optimized-plan := (plan.plan-explain opt-plan))))

;;; Policy-Driven First-Class `PlanCombination.`

(def (make-feature-plan-combination (name : :symbol)
                                    (build-plan : :procedure)
                                    admit?: (admit? comb.qualified-contribution?)
                                    passes: (passes '())
                                    optimize?: (optimize? #t))
  (plan.plan-method-combination name build-plan
    admit?: admit? passes: passes optimize?: optimize?))
