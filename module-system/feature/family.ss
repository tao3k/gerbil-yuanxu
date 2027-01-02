;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Sealed Nested Feature Families and Structural Family Contracts built directly
;;; on `gerbil-poo` (`:clan/poo/mop/methods/{families,family-contracts}`).
;;;
;;; Combines Yuanxu's default-closed Core Extension Policy Algebra with
;;; `NestedFamily.` C4 diamond family composition, BETA suffix / Newspeak
;;; flattened-mixin strategy diagnostics, non-monotonic `replace:` barriers,
;;; `MethodCombination.` nested operations, `SkewLens.` member refocusing, and
;;; declarative structural `FamilyContract.` verification
;;; (`YuanxuProof.FeatureSystem.FamilyAndDictionary`,
;;;  `YuanxuProof.FeatureSystem.RetroactiveSuiteAndContract`).
(import (only-in :std/list/list assq)
        (runtime: :clan/poo/object)
        (only-in :clan/poo/type SkewLens.)
        (prefix-in :clan/poo/mop/methods/protocol proto.)
        (prefix-in :clan/poo/mop/methods/families fam.)
        (prefix-in :clan/poo/mop/methods/family-contracts fc.)
        ./extension)

(export (struct-out feature-family)
        new-core-feature-family
        extend-feature-family
        compose-feature-families
        feature-family-name
        feature-family-member
        feature-family-has-member?
        feature-family-member-names
        feature-family-precedence-names
        feature-family-member-contributions
        feature-family-interface
        feature-family-suffix?
        feature-family-strategy
        feature-family-monotonic?
        feature-family-tree-dag?
        feature-family-single-inheritance?
        feature-family-matches-beta-suffix?
        feature-family-matches-newspeak-mixins?
        focus-feature-family-member
        feature-member-contract
        new-feature-family-contract
        feature-family-contract-interface
        feature-family-contract-violations
        feature-family-conforms?
        assert-feature-family-conforms!)

(defstruct feature-family
  ((name :- :symbol)
   (family :- object)
   (extension-points :- :list))
  final: #t transparent: #t)

(def (valid-family-policy? policy) => :boolean
  (if (or (eq? policy 'extend)
          (eq? policy 'replace)
          (and (pair? policy)
               (eq? (car policy) 'combine)
               (proto.method-combination? (cdr policy))))
    #t #f))

(def (policy-equal? a b) => :boolean
  (cond
    ((eq? a b) #t)
    ((and (pair? a) (pair? b) (eq? (car a) 'combine) (eq? (car b) 'combine))
     (eq? (cdr a) (cdr b)))
    (else #f)))

(def (lookup-family-policy (points : :list) (member : :symbol))
  (let (entry (assq member points))
    (and entry (cdr entry))))

(def (build-core-member-spec entry (points : :list))
  (unless (and (pair? entry) (symbol? (car entry)) (procedure? (cdr entry)))
    (raise (FeatureExtensionError
             "Core feature family member must be (symbol . builder-procedure)"
             code: 'invalid-family-member where: 'new-core-feature-family
             irritants: (list entry))))
  (def member-name (car entry))
  (def builder (cdr entry))
  (def pol (lookup-family-policy points member-name))
  (if (and (pair? pol) (eq? (car pol) 'combine))
    (fam.combined-member-spec member-name (cdr pol) builder)
    (fam.extend-member-spec member-name builder)))

(def (new-core-feature-family (name : :symbol)
                              (members : :list)
                              extension-points: (extension-points '())
                              suffix?: (suffix? #f)
                              strategy: (strategy 'c4))
  => feature-family
  (def member-names
    (map (lambda (entry)
           (unless (and (pair? entry) (symbol? (car entry)))
             (raise (FeatureExtensionError
                      "Core feature family member must start with a symbol name"
                      code: 'invalid-family-member where: 'new-core-feature-family
                      irritants: (list entry))))
           (car entry))
         members))
  (for-each
    (lambda (ep)
      (unless (and (pair? ep) (symbol? (car ep)) (valid-family-policy? (cdr ep)))
        (raise (FeatureExtensionError
                 "Invalid feature family extension-point policy"
                 code: 'invalid-family-policy where: 'new-core-feature-family
                 irritants: (list name ep))))
      (unless (memq (car ep) member-names)
        (raise (FeatureExtensionError
                 "Feature family extension-point targets undeclared Core member"
                 code: 'undeclared-family-extension-point where: 'new-core-feature-family
                 irritants: (list name (car ep))))))
    extension-points)
  (def specs (map (lambda (entry) (build-core-member-spec entry extension-points)) members))
  (make-feature-family
    name
    (fam.make-family name '() specs suffix?: suffix? strategy: strategy)
    extension-points))

(def (admit-family-contribution (points : :list) (family-name : :symbol) contrib)
  (unless (and (list? contrib)
               (= (length contrib) 3)
               (symbol? (car contrib))
               (memq (cadr contrib) '(extend replace combine))
               (procedure? (caddr contrib)))
    (raise (FeatureExtensionError
             "Feature family contribution must be (list member-name mode builder)"
             code: 'invalid-family-contribution where: 'extend-feature-family
             irritants: (list family-name contrib))))
  (def member-name (car contrib))
  (def mode (cadr contrib))
  (def builder (caddr contrib))
  (def policy (lookup-family-policy points member-name))
  (unless policy
    (raise (FeatureExtensionError
             "Cannot extend or replace sealed nested member absent from Core extension-points"
             code: 'sealed-family-member-forbidden where: 'extend-feature-family
             irritants: (list family-name member-name mode))))
  (cond
    ((eq? policy 'extend)
     (when (eq? mode 'replace)
       (raise (FeatureExtensionError
                "Core extension-point policy 'extend disallows non-monotonic 'replace barrier"
                code: 'family-policy-disallows-replace where: 'extend-feature-family
                irritants: (list family-name member-name))))
     (unless (eq? mode 'extend)
       (raise (FeatureExtensionError
                "Feature family contribution mode does not match Core 'extend policy"
                code: 'family-policy-mismatch where: 'extend-feature-family
                irritants: (list family-name member-name mode policy))))
     (fam.extend-member-spec member-name builder))
    ((eq? policy 'replace)
     (cond
       ((eq? mode 'replace) (fam.replace-member-spec member-name builder))
       ((eq? mode 'extend) (fam.extend-member-spec member-name builder))
       (else
        (raise (FeatureExtensionError
                 "Feature family contribution mode does not match Core 'replace policy"
                 code: 'family-policy-mismatch where: 'extend-feature-family
                 irritants: (list family-name member-name mode policy))))))
    ((and (pair? policy) (eq? (car policy) 'combine))
     (unless (eq? mode 'combine)
       (raise (FeatureExtensionError
                "Feature family contribution mode must be 'combine for combined Core member"
                code: 'family-policy-mismatch where: 'extend-feature-family
                irritants: (list family-name member-name mode policy))))
     (fam.combined-member-spec member-name (cdr policy) builder))
    (else
     (raise (FeatureExtensionError
              "Unsupported feature family extension policy"
              code: 'invalid-family-policy where: 'extend-feature-family
              irritants: (list family-name member-name policy))))))

(def (extend-feature-family (base : feature-family)
                            (name : :symbol)
                            (contributions : :list)
                            suffix?: (suffix? #f)
                            strategy: (strategy 'c4))
  => feature-family
  (def specs
    (map (lambda (c) (admit-family-contribution base.extension-points name c))
         contributions))
  (make-feature-family
    name
    (fam.extend-family-object name (list base.family) specs
      suffix?: suffix? strategy: strategy)
    base.extension-points))

(def (intersect-family-policies (parents : :list) (name : :symbol)) => :list
  (def first-points (feature-family-extension-points (car parents)))
  (let loop ((rest (cdr parents)) (shared first-points))
    (if (null? rest)
      shared
      (let ((other-points (feature-family-extension-points (car rest))))
        (loop (cdr rest)
              (let inner ((xs shared) (acc '()))
                (if (null? xs)
                  (reverse acc)
                  (let* ((ep (car xs))
                         (other-pol (lookup-family-policy other-points (car ep))))
                    (cond
                      ((not other-pol) (inner (cdr xs) acc))
                      ((policy-equal? (cdr ep) other-pol)
                       (inner (cdr xs) (cons ep acc)))
                      (else
                       (raise (FeatureExtensionError
                                "Parent feature families declare conflicting extension policies"
                                code: 'family-policy-mismatch where: 'compose-feature-families
                                irritants: (list name (car ep) (cdr ep) other-pol)))))))))))))

(def (compose-feature-families (name : :symbol)
                               (parents : :list)
                               contributions: (contributions '())
                               suffix?: (suffix? #f)
                               strategy: (strategy 'c4))
  => feature-family
  (when (null? parents)
    (raise (FeatureExtensionError
             "compose-feature-families requires at least one parent feature-family"
             code: 'empty-family-parents where: 'compose-feature-families
             irritants: (list name))))
  (for-each
    (lambda (p)
      (unless (feature-family? p)
        (raise (FeatureExtensionError
                 "compose-feature-families parent must be a feature-family"
                 code: 'invalid-family-parent where: 'compose-feature-families
                 irritants: (list name p)))))
    parents)
  (def shared-points (intersect-family-policies parents name))
  (def specs
    (map (lambda (c) (admit-family-contribution shared-points name c))
         contributions))
  (make-feature-family
    name
    (fam.extend-family-object name (map feature-family-family parents) specs
      suffix?: suffix? strategy: strategy)
    shared-points))

(def (unwrap-feature-family ff) => object
  (if (feature-family? ff)
    (feature-family-family ff)
    (using (ff : object) ff)))

(def (feature-family-member ff (member : :symbol))
  (fam.family-member (unwrap-feature-family ff) member))

(def (feature-family-has-member? ff (member : :symbol)) => :boolean
  (fam.family-has-member? (unwrap-feature-family ff) member))

(def (feature-family-member-names ff) => :list
  (fam.family-member-names (unwrap-feature-family ff)))

(def (feature-family-precedence-names ff) => :list
  (fam.family-precedence-names (unwrap-feature-family ff)))

(def (feature-family-member-contributions ff (member : :symbol)) => :list
  (fam.family-member-contributions (unwrap-feature-family ff) member))

(def (feature-family-interface ff)
  (fam.poo-family-of (unwrap-feature-family ff)))

(def (feature-family-suffix? ff) => :boolean
  (fam.family-suffix? (unwrap-feature-family ff)))

(def (feature-family-strategy ff) => :symbol
  (fam.family-strategy (unwrap-feature-family ff)))

(def (feature-family-monotonic? ff) => :boolean
  (fam.family-monotonic? (unwrap-feature-family ff)))

(def (feature-family-tree-dag? ff) => :boolean
  (fam.family-tree-dag? (unwrap-feature-family ff)))

(def (feature-family-single-inheritance? ff) => :boolean
  (fam.family-single-inheritance? (unwrap-feature-family ff)))

(def (feature-family-matches-beta-suffix? ff) => :boolean
  (fc.family-matches-beta-suffix? (unwrap-feature-family ff)))

(def (feature-family-matches-newspeak-mixins? ff) => :boolean
  (fc.family-matches-newspeak-mixins? (unwrap-feature-family ff)))

(def (focus-feature-family-member (ff : feature-family)
                                  (member : :symbol)
                                  (updater : :procedure))
  => feature-family
  (def policy (lookup-family-policy ff.extension-points member))
  (unless (and policy (or (eq? policy 'extend) (eq? policy 'replace)))
    (raise (FeatureExtensionError
             "Cannot refocus sealed or non-prototype nested member via SkewLens"
             code: 'sealed-family-member-forbidden where: 'focus-feature-family-member
             irritants: (list ff.name member))))
  (def lens (fam.family-member-skew-lens member))
  (def updated-family ((.call SkewLens. .update lens updater) ff.family))
  (make-feature-family (fam.family-name updated-family) updated-family ff.extension-points))

;;; Structural Nested Family Contracts (`FamilyContract.` + `PooFamilyContract`)

(def feature-member-contract fc.member-contract)
(def new-feature-family-contract fc.make-family-contract)
(def feature-family-contract-interface fc.poo-family-contract-of)

(def (feature-family-contract-violations (contract : object) ff) => :list
  (fc.family-contract-violations contract (unwrap-feature-family ff)))

(def (feature-family-conforms? (contract : object) ff) => :boolean
  (fc.family-conforms? contract (unwrap-feature-family ff)))

(def (assert-feature-family-conforms! (contract : object) (ff : feature-family))
  => feature-family
  (def vs (feature-family-contract-violations contract ff))
  (unless (null? vs)
    (raise (FeatureExtensionError
             "Feature family violates declared structural FamilyContract"
             code: 'family-contract-violation where: 'assert-feature-family-conforms!
             irritants: (list (fc.family-contract-name contract) ff.name vs))))
  ff)
