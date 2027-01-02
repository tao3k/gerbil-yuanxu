;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;;
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Boundary: owns the POO prototypes for features, profiles, selections, and receipts.
;;; Invariant: model objects remain inert values; resolution and runtime effects live elsewhere.
(import (only-in :std/list/list map)
        (runtime: :clan/poo/object)
        :tao3k/yuanxu/composition/roles
        :tao3k/yuanxu/utilities/functional)

(export feature-descriptor-base
        feature-spec-compose
        feature-schema-version
        feature-category
        feature-required-dependencies
        feature-optional-dependencies
        feature-implied-modules
        feature-conflicts-with
        feature-required-features
        feature-optional-features
        feature-conflicting-features
        feature-option-schema
        feature-option-value
        feature-option-values
        feature-option-schemas
        feature-components
        feature-policy-contributions
        feature-strategy-contributions
        feature-adapter-requirements
        feature-projections
        feature-descriptor
        feature-selection
        feature-profile
        feature-diagnostic
        feature-activation-plan
        +feature-projection-request-kind+
        feature-projection-request
        feature-projection-request?
        defpoo-feature-projection-request)

(def (one-feature-slot slot value)
  (using (slot : :symbol)
    (object<-alist (list (cons slot value)))))

(def (feature-descriptor-base (feature-id : :symbol) (owner-module-id : :symbol))
  (.o (feature-id := feature-id)
      (owner-module-id := owner-module-id)))

(def (feature-spec-compose (base :~ object?) . fragments)
  (apply role-instance-overlay (cons base fragments)))

(def (feature-category (category : :symbol))
  (one-feature-slot 'category category))

(def (feature-schema-version (schema-version : :integer))
  (one-feature-slot 'schema-version schema-version))

(def (feature-required-dependencies . feature-ids)
  (one-feature-slot 'requires feature-ids))

(def (feature-optional-dependencies . feature-ids)
  (one-feature-slot 'optional-requires feature-ids))

(def (feature-implied-modules . module-ids)
  (one-feature-slot 'implied-modules module-ids))

(def (feature-conflicts-with . feature-ids)
  (one-feature-slot 'conflicts feature-ids))

(def (feature-descriptor-ids descriptors)
  (using (descriptors : :list)
    (map
   (lambda (descriptor) (.ref descriptor 'feature-id))
   descriptors)))

(def (feature-required-features . descriptors)
  (apply feature-required-dependencies
         (feature-descriptor-ids descriptors)))

(def (feature-optional-features . descriptors)
  (apply feature-optional-dependencies
         (feature-descriptor-ids descriptors)))

(def (feature-conflicting-features . descriptors)
  (apply feature-conflicts-with
         (feature-descriptor-ids descriptors)))

(def (feature-option-schema (option-id : :symbol) value-type default-value (required? : :boolean))
  (.o (kind := 'feature-option-schema)
      (option-id := option-id)
      (value-type := value-type)
      (default-value := default-value)
      (required? := required?)))

(def (feature-option-value (option-id : :symbol) value)
  (.o (kind := 'feature-option-value)
      (option-id := option-id)
      (value := value)))

(def (feature-option-values . option-values)
  (.o (kind := 'feature-option-values)
      (values := (copy-feature-values option-values))))

(def (feature-option-schemas . option-schemas)
  (one-feature-slot 'option-schemas option-schemas))

(def (feature-components . components)
  (one-feature-slot 'components components))

(def (feature-policy-contributions . contributions)
  (one-feature-slot 'policy-contributions contributions))

(def (feature-strategy-contributions . contributions)
  (one-feature-slot 'strategy-contributions contributions))

(def (feature-adapter-requirements . requirements)
  (one-feature-slot 'adapter-requirements requirements))

(def (feature-projections . projections)
  (one-feature-slot 'projections projections))

(def (feature-slot/default object slot default-value)
  (using ((object :~ object?) (slot : :symbol))
    (if (.slot? object slot)
    (.ref object slot)
    default-value)))

(def (copy-feature-values items)
  (using (items : :list)
    (map (lambda (value) value) items)))

(def (feature-descriptor (spec :~ object?))
  (unless (.slot? spec 'feature-id)
    (error "missing required POO Feature slot" 'feature-id))
  (unless (.slot? spec 'owner-module-id)
    (error "missing required POO Feature slot" 'owner-module-id))
  (.o (kind := 'feature-descriptor)
      (feature-id := (.ref spec 'feature-id))
      (schema-version := (feature-slot/default spec 'schema-version 1))
      (owner-module-id := (.ref spec 'owner-module-id))
      (category := (feature-slot/default spec 'category 'uncategorized))
      (requires := (copy-feature-values (feature-slot/default spec 'requires '())))
      (optional-requires := (copy-feature-values (feature-slot/default spec 'optional-requires '())))
      (implied-modules := (copy-feature-values (feature-slot/default spec 'implied-modules '())))
      (conflicts := (copy-feature-values (feature-slot/default spec 'conflicts '())))
      (option-schemas := (copy-feature-values (feature-slot/default spec 'option-schemas '())))
      (components := (copy-feature-values (feature-slot/default spec 'components '())))
      (policy-contributions := (copy-feature-values (feature-slot/default spec 'policy-contributions '())))
      (strategy-contributions := (copy-feature-values (feature-slot/default spec 'strategy-contributions '())))
      (adapter-requirements := (copy-feature-values (feature-slot/default spec 'adapter-requirements '())))
      (projections := (copy-feature-values (feature-slot/default spec 'projections '())))))

(def (empty-feature-options)
  (feature-option-values))

(def (feature-selection (descriptor :~ object?) (option-values (empty-feature-options)))
  (.o (kind := 'feature-selection)
      (feature-id := (.ref descriptor 'feature-id))
      (descriptor := descriptor)
      (option-values := option-values)))

(def (feature-profile (profile-id : :symbol) (selections : :list) (contracts : :list := '()))
  (.o (kind := 'feature-profile)
      (profile-id := profile-id)
      (selections := (copy-feature-values selections))
      (contracts := (copy-feature-values contracts))))

(def (feature-diagnostic (code : :symbol) feature-id related-id detail)
  (.o (kind := 'feature-diagnostic)
      (code := code)
      (feature-id := feature-id)
      (related-id := related-id)
      (detail := detail)))

(def (feature-activation-plan (profile :~ object?) (status : :symbol) (ordered-selections : :list)
                              (feature-ids : :list) (diagnostics : :list))
  (.o (kind := 'feature-activation-plan)
      (profile := profile)
      (profile-id := (.ref profile 'profile-id))
      (status := status)
      (ordered-selections := (copy-feature-values ordered-selections))
      (feature-ids := (copy-feature-values feature-ids))
      (diagnostics := (copy-feature-values diagnostics))))

(def +feature-projection-request-kind+
  'yuanxu.feature-projection-request.v1)

(def (feature-projection-request request-id projection-id schema-id)
  (.o (kind := +feature-projection-request-kind+)
      (schema-version := 1)
      (request-id := request-id)
      (projection-id := projection-id)
      (schema-id := schema-id)))

(def (feature-projection-request? value) => :boolean
  (if (with-catch
        (lambda (_failure) #f)
        (lambda ()
          (and (object? value)
               (eq? (.ref value 'kind) +feature-projection-request-kind+)
               (.ref value 'request-id)
               (.ref value 'projection-id)
               (.ref value 'schema-id)
               #t)))
    #t #f))

(defrules defpoo-feature-projection-request
  (request-id projection-id schema-id)
  ((_ binding
      (request-id semantic-id)
      (projection-id case-projection-id)
      (schema-id projection-schema-id))
   (def binding
     (feature-projection-request
      semantic-id case-projection-id projection-schema-id))))
