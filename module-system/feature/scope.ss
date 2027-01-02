;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later
;;; Selected Feature refinements and declarative extensions share the same scope write fence.
;;; Enforces `YuanxuProof.FeatureSystem.SealedScopeBridge`:
;;; - When Core declares `extension-points:`, unconstrained `refine:` callbacks are refused
;;;   fail-closed (`unconstrained-refine-forbidden`) and features compose through the
;;;   default-closed Extension Policy Algebra (`module-system/feature/extension.ss`).
;;; - When Core omits `extension-points:`, declarative `extends:`/`over:` writes refuse
;;;   fail-closed (`sealed-slot-override-forbidden`) while legacy `refine:` stays intact.
(import (runtime: :clan/poo/object)
        (only-in :clan/poo/type Type. define-type element? validate)
        (only-in :tao3k/yuanxu/module-system/source/publication
                 ModuleFeatureRefinementContract admit-module-value!)
        (prefix-in :tao3k/yuanxu/module-system/feature/extension ext.))
(export refine-module-scope compose-module-features module-feature-scope-contract)

(def (call-with-scope-protection candidate ancestor action)
  (using ((candidate :~ object?) (ancestor :~ object?) (action : :procedure))
    (instantiate-object! candidate)
  (parameterize ((active-object-constructions
                   (cons candidate (cons ancestor (active-object-constructions)))))
    (action))))

(def (refine-module-scope (candidate :~ object?) (ancestor :~ object?) (refine : :procedure))
  (call-with-scope-protection candidate ancestor (lambda () (refine candidate))))

(def (feature-slot-or (feature :~ object?) (slot : :symbol) default)
  (if (.slot? feature slot) (.ref feature slot) default))

(def (feature-descriptor->module (feature :~ object?))
  (def id (feature-slot-or feature 'feature-id 'anonymous-feature))
  (def owner (feature-slot-or feature 'owner-module-id id))
  (ext.make-feature-module
    id
    owner
    (feature-slot-or feature 'requires '())
    (feature-slot-or feature 'implies '())
    (feature-slot-or feature 'conflicts '())
    (feature-slot-or feature 'extends #f)
    (feature-slot-or feature 'over #f)
    (feature-slot-or feature 'contract #f)
    (feature-slot-or feature 'exports #f)))

;; STAGE is the linker's existing supported callback boundary. No result or
;; acceptance verdict is cached here; each selected graph admits independently.
(def (compose-module-features (base :~ object?) (features : :list) (stage : :procedure)
                              extension-points: (extension-points #f))
  (if extension-points
    ;; Default-Closed Sealed Core Mode: parse Core extension points once, reject any
    ;; unconstrained `refine:` hook, and compose declarative `extends:`/`over:`/`exports:`.
    (let ((points (ext.parse-points extension-points)))
      (def modules
        (map
          (lambda (feature)
            (def id (.ref feature 'feature-id))
            (stage 'feature-declaration id
              (lambda ()
                (unless (element? ModuleFeatureRefinementContract feature)
                  (error "invalid Module Feature declaration" id))
                (when (and (.slot? feature 'refine) (.ref feature 'refine))
                  (raise (ext.FeatureExtensionError
                           "Sealed Core declaring extension-points: forbids unconstrained refine: callback"
                           code: 'unconstrained-refine-forbidden
                           where: 'compose-module-features
                           irritants: (list id))))))
            (feature-descriptor->module feature))
          features))
      (if (null? modules)
        (values (.cc base '%active-features '()) '())
        (stage 'feature-extension (ext.feature-module-id (car modules))
          (lambda ()
            (call-with-scope-protection base base
              (lambda ()
                (ext.compose base points modules)))))))
    ;; Legacy Mode (Core omitted `extension-points:`): keep legacy `refine:` working,
    ;; while still refusing declarative `extends:`/`over:` fail-closed (default-closed Core).
    (let loop ((scope base) (remaining features) (contracts '()))
      (if (null? remaining) (values scope (reverse contracts))
        (let* ((feature (car remaining))
               (id (.ref feature 'feature-id))
               (_checked
                 (stage 'feature-declaration id
                   (lambda ()
                     (unless (element? ModuleFeatureRefinementContract feature)
                       (error "invalid Module Feature refinement" id))
                     (when (or (and (.slot? feature 'extends) (.ref feature 'extends))
                               (and (.slot? feature 'over) (.ref feature 'over)))
                       (raise (ext.FeatureExtensionError
                                "Core module declared no extension-points:; all Core slots are sealed"
                                code: 'sealed-slot-override-forbidden
                                where: 'compose-module-features
                                irritants: (list id)))))))
               (refine (and (.slot? feature 'refine) (.ref feature 'refine)))
               (contract (and (.slot? feature 'contract) (.ref feature 'contract)))
               (next
                 (if (not refine) scope
                   (stage 'feature-refinement id
                     (lambda ()
                       (def value (refine-module-scope scope base refine))
                       (unless (object? value)
                         (error "Module Feature refinement must return a POO scope" id))
                       value)))))
          (loop next (cdr remaining)
            (if contract (cons (cons id contract) contracts) contracts)))))))

;; Feature Contracts are additional obligations on the SAME Core-normalized
;; receiver. A Feature supplies defaults/transformations through REFINE or
;; declarative EXTENDS/OVER, not a discarded normalization output. All native
;; validation obligations still run.
(def (check-module-feature-contracts! scope core contracts context stage owner)
  (using ((scope :~ object?) (core :~ object?) (contracts : :list) (stage : :procedure))
    (for-each
    (lambda (entry)
      (stage 'feature-admission (car entry)
        (lambda ()
          (call-with-scope-protection scope scope
            (lambda ()
              (with-catch
                (lambda (cause)
                  (error "Module Feature Contract rejected scope" owner (car entry) cause))
                (lambda () (admit-module-value! (cdr entry) scope context)))
              (unless (element? (cdr entry) scope)
                (error "Module Feature Contract requires refinement of the final scope" (car entry))))))))
    contracts)
  (unless (null? contracts)
    (stage 'feature-core-admission (.ref core 'identity)
      (lambda ()
        (call-with-scope-protection scope scope
          (lambda ()
            (unless (element? core scope)
              (error "Module Feature invalidated its Core Contract" (.ref core 'identity))))))))))

;; Retain the native Type on the linked record: a consumer's later dependency
;; refinement must satisfy the same Feature obligations, not just Core's shape.
(define-type (ModuleFeatureScopeContract. @ Type. provider obligations context stage owner)
  identity: (.ref provider 'identity)
  .element?:
  (lambda (scope)
    (and (element? provider scope)
         (andmap (lambda (entry) (element? (cdr entry) scope)) obligations)))
  .validate:
  (lambda (candidate)
    (def scope (validate provider candidate))
    (check-module-feature-contracts! scope provider obligations context stage owner)
    scope))

(def (module-feature-scope-contract (baseline :~ object?) (contributions : :list) scope-context (run-stage : :procedure) owner)
  (if (null? contributions) baseline
    (.cc ModuleFeatureScopeContract.
      provider: baseline obligations: contributions context: scope-context stage: run-stage owner: owner)))
