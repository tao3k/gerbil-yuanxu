;;; -*- Gerbil -*-
;;; SPDX-FileCopyrightText: 2026 tao3k team and Contributors
;;; SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

;;; Anti-Agent Structural & Composition Hard Contracts.
;;; Enforces the Lean 4 verified invariants in
;;; `YuanxuProof.ModuleSystem.Authoring.StructuralContracts`:
;;; - Mandatory sibling Plane A facade `<dir>/<name>.ss` for Core & Feature.
;;; - Strict Core Schema (`types.ss`, `objects.ss`, `build.ss`, `core:`).
;;; - Lean Feature sub-modules (zero Core ceremony; forbids `core:` & `refine:`).
;;; - Composition verb/policy & `constant:` Record field guardrails.
(import (only-in :gerbil/runtime/hash make-hash-table-eq)
        (only-in :gerbil/runtime/readtable __*readtable*)
        (only-in :std/error Error Error:::init! deferror-class)
        :std/iter
        (only-in :std/list/list filter)
        (only-in :clan/poo/type Type Type. define-type element? validate)
        ../feature)

(export AuthoringContractError AuthoringContractError::t AuthoringContractError?
        authoring-contract-error? AuthoringContractError-code
        (struct-out module-layout-snapshot)
        (struct-out structural-violation)
        inspect-module-layout
        SiblingFacadeContract
        CoreModuleContract
        FeatureModuleContract
        admit-layout!
        admit-core-module!
        admit-feature-module!
        admit-composition!)

;;; Structured contract violation error (Gerbil v0.19.1 `deferror-class`)

(def (init-authoring-error! self (message : :string)
                            code: (code : :symbol := 'authoring-contract-error)
                            where: (where #f)
                            irritants: (irritants '()))
  (Error:::init! self message where: where irritants: irritants)
  (set! (@ self code) code))

(deferror-class AuthoringContractError (code) authoring-contract-error? init-authoring-error!)

(def (raise-authoring-error (where : :symbol) (code : :symbol) (message : :string) . irritants)
  (raise (AuthoringContractError message code: code where: where irritants: irritants)))

;;; Sealed layout snapshot & diagnostic carriers

(defstruct module-layout-snapshot
  ((dir :- :string)
   (name :- :string)
   (kind :- :symbol)
   (sibling-facade-path :- :string)
   (has-sibling-facade? :- :boolean)
   (has-interface-manifest? :- :boolean)
   (has-core-schema? :- :boolean)
   (has-core-objects? :- :boolean)
   (has-build-script? :- :boolean)
   (redundant-api-files :- :list)
   (interface-reexports-sibling? :- :boolean)
   (sibling-imports-interface? :- :boolean))
  final: #t transparent: #t)

(defstruct structural-violation
  ((code :- :symbol)
   (target :- :string)
   detail)
  final: #t transparent: #t)

;;; Pure syntactic scanners for Plane A / Plane B separation

(def (read-scheme-forms (path : :string)) => :list
  (if (not (file-exists? path))
    '()
    (let (forms
           (with-catch
             (lambda (_cause) '())
             (lambda ()
               (call-with-input-file path
                 (lambda (port)
                   (input-port-readtable-set! port __*readtable*)
                   (let loop ((acc '()))
                     (let (form (read port))
                       (if (eof-object? form)
                         (reverse acc)
                         (loop (cons form acc))))))))))
      (if (list? forms) forms '()))))

(def (export-spec-uses-import? spec) => :boolean
  (if (match spec
        (['import: . _] #t)
        (['prefix-out inner _] (export-spec-uses-import? inner))
        (['except-out inner . _] (export-spec-uses-import? inner))
        (['rename-out inner . _] (export-spec-uses-import? inner))
        (['only-out inner . _] (export-spec-uses-import? inner))
        (else #f))
    #t #f))

(def (forms-reexport-imports? (forms : :list)) => :boolean
  (if (ormap (lambda (form)
               (and (pair? form)
                    (eq? (car form) 'export)
                    (ormap export-spec-uses-import? (cdr form))))
             forms)
    #t #f))

(def (import-spec-targets-interface? spec (module-name : :string)) => :boolean
  (def rel-base (string-append "./" module-name "/interface"))
  (def rel-ss (string-append rel-base ".ss"))
  (def bare-base (string-append module-name "/interface"))
  (def bare-ss (string-append bare-base ".ss"))
  (def sym-rel (string->symbol rel-base))
  (def sym-suffix (string-append "/" module-name "/interface"))
  (if (let walk ((node spec))
        (cond
          ((string? node)
           (or (string=? node rel-base)
               (string=? node rel-ss)
               (string=? node bare-base)
               (string=? node bare-ss)))
          ((symbol? node)
           (let (s (symbol->string node))
             (or (eq? node sym-rel)
                 (string=? s rel-base)
                 (string-suffix? sym-suffix s))))
          ((pair? node)
           (or (walk (car node)) (walk (cdr node))))
          (else #f)))
    #t #f))

(def (forms-import-own-interface? (forms : :list) (module-name : :string)) => :boolean
  (if (ormap (lambda (form)
               (and (pair? form)
                    (eq? (car form) 'import)
                    (ormap (cut import-spec-targets-interface? <> module-name) (cdr form))))
             forms)
    #t #f))

(def (inspect-module-layout (dir : :string) (kind : :symbol)) => module-layout-snapshot
  (unless (memq kind '(core feature))
    (raise-authoring-error 'inspect-module-layout 'invalid-module-kind
                           "Module kind must be 'core or 'feature" kind))
  (def clean-dir (path-strip-trailing-directory-separator dir))
  (def mod-name (path-strip-directory clean-dir))
  (def parent-dir (path-directory clean-dir))
  (def sibling-path (path-expand (string-append mod-name ".ss") parent-dir))
  (def interface-path (path-expand "interface.ss" clean-dir))
  (def has-sibling? (if (file-exists? sibling-path) #t #f))
  (def has-interface? (if (file-exists? interface-path) #t #f))
  (def has-schema? (if (file-exists? (path-expand "types.ss" clean-dir)) #t #f))
  (def has-objects? (if (file-exists? (path-expand "objects.ss" clean-dir)) #t #f))
  (def has-build? (if (file-exists? (path-expand "build.ss" clean-dir)) #t #f))
  (def redundant-apis
    (filter (lambda (fname) (file-exists? (path-expand fname clean-dir)))
            '("api.ss" "exports.ss" "index.ss")))
  (def interface-forms (if has-interface? (read-scheme-forms interface-path) '()))
  (def sibling-forms (if has-sibling? (read-scheme-forms sibling-path) '()))
  (make-module-layout-snapshot
    clean-dir
    mod-name
    kind
    sibling-path
    has-sibling?
    has-interface?
    has-schema?
    has-objects?
    has-build?
    redundant-apis
    (forms-reexport-imports? interface-forms)
    (forms-import-own-interface? sibling-forms mod-name)))

;;; Hard Layout Contract (`admitLayout` in `StructuralContracts.lean`)

(def (layout-first-violation (snap : module-layout-snapshot))
  (cond
    ((not snap.has-sibling-facade?)
     (make-structural-violation 'missing-sibling-facade snap.dir snap.sibling-facade-path))
    ((not snap.has-interface-manifest?)
     (make-structural-violation 'missing-interface-manifest snap.dir "interface.ss"))
    ((pair? snap.redundant-api-files)
     (make-structural-violation 'redundant-api-middleman-forbidden snap.dir snap.redundant-api-files))
    (snap.interface-reexports-sibling?
     (make-structural-violation 'mixed-plane-export-in-interface snap.dir "interface.ss"))
    (snap.sibling-imports-interface?
     (make-structural-violation 'reverse-import-facade-to-interface snap.dir snap.sibling-facade-path))
    ((eq? snap.kind 'core)
     (cond
       ((not snap.has-core-schema?)
        (make-structural-violation 'missing-core-schema-file snap.dir "types.ss"))
       ((not snap.has-core-objects?)
        (make-structural-violation 'missing-core-objects-file snap.dir "objects.ss"))
       ((not snap.has-build-script?)
        (make-structural-violation 'missing-core-build-script snap.dir "build.ss"))
       (else #f)))
    ;; Feature sub-modules require ZERO Core ceremony (`types.ss`/`objects.ss`/`build.ss`).
    (else #f)))

(def (admit-layout! (snap : module-layout-snapshot)) => module-layout-snapshot
  (def violation (layout-first-violation snap))
  (when violation
    (using (violation :- structural-violation)
      (raise-authoring-error 'admit-layout! violation.code
                             "Module directory violates Yuanxu structural layout contract"
                             violation.target violation.detail)))
  snap)

(define-type (SiblingFacadeContract @ Type.)
  .element?: (lambda (x) (and (module-layout-snapshot? x) (not (layout-first-violation x))))
  .validate: (lambda (x)
               (unless (module-layout-snapshot? x)
                 (raise-authoring-error 'SiblingFacadeContract 'invalid-layout-snapshot
                                        "Expected a module-layout-snapshot" x))
               (admit-layout! x)))

;;; Hard Core Module Manifest Contract (`admitManifest .core` in `StructuralContracts.lean`)

(def (admit-core-module! manifest) => object
  (unless (object? manifest)
    (raise-authoring-error 'admit-core-module! 'invalid-core-manifest
                           "Core module manifest must be a POO object" manifest))
  (using (manifest :- object)
    (when (.slot? manifest 'refine)
      (raise-authoring-error 'admit-core-module! 'unconstrained-refine-forbidden
                             "Unconstrained refine: callback is forbidden; declare extension-points:"
                             manifest))
    (unless (and (.slot? manifest 'identity) (symbol? (.ref manifest 'identity)))
      (raise-authoring-error 'admit-core-module! 'invalid-core-manifest
                             "Core module manifest must declare symbolic identity:" manifest))
    (unless (and (.slot? manifest 'core) (object? (.ref manifest 'core)))
      (raise-authoring-error 'admit-core-module! 'core-missing-core-block
                             "Core module must declare core: block" (.ref manifest 'identity)))
    (let (core (.ref manifest 'core))
      (when (.slot? core 'refine)
        (raise-authoring-error 'admit-core-module! 'unconstrained-refine-forbidden
                               "Core block cannot declare unconstrained refine:"
                               (.ref manifest 'identity)))
      (unless (and (.slot? core 'scope-contract)
                   (object? (.ref core 'scope-contract))
                   (element? Type (.ref core 'scope-contract)))
        (raise-authoring-error 'admit-core-module! 'core-missing-scope-contract
                               "Core module must declare a valid POO Type in core.scope-contract"
                               (.ref manifest 'identity)))
      (unless (and (.slot? core 'exports) (object? (.ref core 'exports)))
        (raise-authoring-error 'admit-core-module! 'core-missing-exports
                               "Core module must declare a POO object in core.exports"
                               (.ref manifest 'identity)))
      (let ((contract (.ref core 'scope-contract))
            (exports (.ref core 'exports)))
        (unless (element? contract exports)
          (raise-authoring-error 'admit-core-module! 'core-exports-contract-violation
                                 "Core exports do not satisfy declared core.scope-contract"
                                 (.ref manifest 'identity)))
        (when (.slot? core 'extension-points)
          (let ((raw-points (.ref core 'extension-points)))
            (unless (object? raw-points)
              (raise-authoring-error 'admit-core-module! 'invalid-extension-points
                                     "core.extension-points must be a POO object"
                                     (.ref manifest 'identity)))
            (let (parsed (feature.parse-points raw-points))
              (for (slot (hash-keys parsed))
                (unless (.slot? exports slot)
                  (raise-authoring-error 'admit-core-module! 'undeclared-extension-point-slot
                                         "Declared extension-point slot is absent from core.exports"
                                         (.ref manifest 'identity) slot))))))))
    manifest))

(define-type (CoreModuleContract @ Type.)
  .element?: (lambda (x)
               (with-catch (lambda (_) #f)
                 (lambda () (admit-core-module! x) #t)))
  .validate: admit-core-module!)

;;; Hard Lean Feature Manifest Contract (`admitManifest .feature` in `StructuralContracts.lean`)

(def (admit-feature-module! manifest
                            folder-name: (folder-name #f)
                            owner-points: (owner-points #f))
  => object
  (unless (object? manifest)
    (raise-authoring-error 'admit-feature-module! 'invalid-feature-manifest
                           "Feature manifest must be a POO object" manifest))
  (using (manifest :- object)
    (when (.slot? manifest 'core)
      (raise-authoring-error 'admit-feature-module! 'feature-cannot-declare-core
                             "Feature sub-module cannot declare a core: block" manifest))
    (when (.slot? manifest 'refine)
      (raise-authoring-error 'admit-feature-module! 'unconstrained-refine-forbidden
                             "Feature sub-module forbids unconstrained refine:; use extends: or over:"
                             manifest))
    (unless (and (.slot? manifest 'identity) (symbol? (.ref manifest 'identity)))
      (raise-authoring-error 'admit-feature-module! 'invalid-feature-manifest
                             "Feature sub-module must declare symbolic identity:" manifest))
    (let (fid (.ref manifest 'identity))
      (when (and folder-name (not (eq? fid folder-name)))
        (raise-authoring-error 'admit-feature-module! 'feature-identity-path-mismatch
                               "Feature identity must match its sub-module folder name"
                               folder-name fid))
      (when owner-points
        (unless (feature.ExtensionPointTable? owner-points)
          (raise-authoring-error 'admit-feature-module! 'invalid-extension-points
                                 "owner-points must be an ExtensionPointTable" owner-points))
        (when (and (.slot? manifest 'extends) (.ref manifest 'extends))
          (let (ext (.ref manifest 'extends))
            (unless (object? ext)
              (raise-authoring-error 'admit-feature-module! 'invalid-feature-manifest
                                     "Feature extends: must be a POO object" fid ext))
            (for (slot (.all-slots ext))
              (unless (hash-key? owner-points slot)
                (raise-authoring-error 'admit-feature-module! 'sealed-slot-override-forbidden
                                       "Feature extends: targets sealed Core slot" fid slot)))))
        (when (and (.slot? manifest 'over) (.ref manifest 'over))
          (let (ovr (.ref manifest 'over))
            (unless (object? ovr)
              (raise-authoring-error 'admit-feature-module! 'invalid-feature-manifest
                                     "Feature over: must be a POO object" fid ovr))
            (for (slot (.all-slots ovr))
              (let (pt (hash-get owner-points slot))
                (unless pt
                  (raise-authoring-error 'admit-feature-module! 'sealed-slot-override-forbidden
                                         "Feature over: targets sealed Core slot" fid slot))
                (with-catch
                  (lambda (cause)
                    (if (and (feature.feature-extension-error? cause)
                             (eq? (feature.FeatureExtensionError-code cause) 'policy-disallows-override))
                      (raise-authoring-error 'admit-feature-module! 'policy-disallows-override
                                             "Feature over: is forbidden on additive extension point"
                                             fid slot (feature.extension-point-policy pt))
                      (raise cause)))
                  (lambda ()
                    (feature.check-verb-policy! pt 'over fid)))))))))
    manifest))

(define-type (FeatureModuleContract @ Type.)
  .element?: (lambda (x)
               (with-catch (lambda (_) #f)
                 (lambda () (admit-feature-module! x) #t)))
  .validate: (lambda (x) (admit-feature-module! x)))

;;; End-to-End Composition Admission Gate

(def (manifest->feature-module (owner : :symbol) (manifest : object)) => feature.feature-module
  (using (mod (feature.feature-module
                (.ref manifest 'identity)
                owner
                (if (.slot? manifest 'requires) (.ref manifest 'requires) '())
                (if (.slot? manifest 'implies) (.ref manifest 'implies) '())
                (if (.slot? manifest 'conflicts) (.ref manifest 'conflicts) '())
                (and (.slot? manifest 'extends) (.ref manifest 'extends))
                (and (.slot? manifest 'over) (.ref manifest 'over))
                (and (.slot? manifest 'contract) (.ref manifest 'contract))
                (and (.slot? manifest 'exports) (.ref manifest 'exports)))
              : feature.feature-module)
    mod))

(def (admit-composition! core-manifest
                         (feature-manifests : :list)
                         (requested-adds : :list)
                         requested-withdrawals: (requested-withdrawals : :list := '()))
  ;; 1. Admit Core manifest & parse its explicit extension-points table.
  (admit-core-module! core-manifest)
  (def owner (.ref core-manifest 'identity))
  (def core (.ref core-manifest 'core))
  (def core-contract (.ref core 'scope-contract))
  (def core-exports (.ref core 'exports))
  (def points
    (if (.slot? core 'extension-points)
      (feature.parse-points (.ref core 'extension-points))
      (:> feature.ExtensionPointTable (make-hash-table-eq))))
  ;; 2. Admit every declared Feature manifest against Core's extension points.
  (def declared (:> feature.FeatureModuleTable (make-hash-table-eq)))
  (for (fmanifest feature-manifests)
    (admit-feature-module! fmanifest owner-points: points)
    (let (fmod (manifest->feature-module owner fmanifest))
      (using (fmod :- feature.feature-module)
        (hash-put! declared fmod.id fmod))))
  ;; 3. Solve withdrawal-dominant selection + deterministic topological order.
  (def plan (feature.resolve declared requested-adds requested-withdrawals))
  (unless (feature.plan-ready? plan)
    (raise-authoring-error 'admit-composition! 'feature-selection-rejected
                           "Feature selection failed dependency or withdrawal checks"
                           owner (feature.feature-plan-diagnostics plan)))
  (def ordered (map (cut hash-ref declared <>) (feature.feature-plan-order plan)))
  ;; 4. Compose features over default-closed Core + validate monotonic contract.
  (let-values (((composed feature-contracts) (feature.compose core-exports points ordered)))
    (def composite-contract (feature.scope-contract core-contract feature-contracts))
    (def validated (validate composite-contract composed))
    (values validated composite-contract plan)))
