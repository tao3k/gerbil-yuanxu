-- SPDX-FileCopyrightText: 2026 tao3k team and Contributors
--
-- SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

import YuanxuProof.FeatureSystem.Extension

/-! Formal model and verification of Yuanxu's Anti-Agent Structural & Composition
Contracts (`module-system/authoring/contracts.ss`):

- Mandatory Sibling Facade (`missing_sibling_facade_refused`,
  `admitted_module_has_sibling_facade`): every managed module directory
  `<dir>/<name>/` (both Core modules AND Feature sub-modules) MUST have its
  paired Plane A sibling facade `<dir>/<name>.ss`, and forbids redundant
  `api.ss` middlemen or mixed Plane A/B `(export (import: ...))` in `interface.ss`.
- Core Schema Enforcement (`core_module_requires_schema_and_core_decl`,
  `core_extension_point_must_exist_in_exports`): every normal (non-Feature)
  module MUST supply its Core Schema (`types.ss`) and declarative `core:`
  specification whose `extension-points:` keys all exist in `core.exports`.
- Lean Feature Contract (`feature_needs_no_core_ceremony`,
  `feature_with_core_block_refused`, `feature_with_refine_refused`): a Feature
  sub-module requires ONLY its sibling facade + `interface.ss` (+ functional
  code), NEVER Core ceremony (`types.ss`/`objects.ss`/`core:` block), and
  forbids unconstrained `refine:` callbacks.
- Composition Over / Extension / Override & Constant-Field Guardrails
  (`over_on_non_overridable_slot_refused`, `constant_record_field_protected_under_merge`):
  `over:` / `override:` is strictly forbidden on `'sealed`, `'append`, and
  `'union` slots; `'merge` protects `constant:` Record fields.
- Constructive Agent-Drift Counterexamples
  (`missing_sibling_allows_internal_path_drift`,
  `unchecked_over_corrupts_append_slot`). -/

namespace YuanxuProof.ModuleSystem.Authoring.StructuralContracts

open YuanxuProof.FeatureSystem.Extension

/-- Distinguishes normal Core modules from toggleable Feature sub-modules. -/
inductive ModuleKind where
  | core
  | feature
deriving Repr, DecidableEq

/-- Concrete directory layout snapshot of a managed module directory. -/
structure ModuleLayout where
  kind : ModuleKind
  hasSiblingFacade : Bool
  hasInterfaceManifest : Bool
  hasCoreSchema : Bool
  hasCoreObjects : Bool
  hasBuildScript : Bool
  hasRedundantApiFile : Bool
  interfaceReexportsSibling : Bool
  siblingImportsInterface : Bool
deriving Repr, DecidableEq

/-- Concrete declaration header parsed from `<mod>/interface.ss`. -/
structure ModuleManifest where
  kind : ModuleKind
  folderName : Nat
  declaredIdentity : Nat
  hasCoreBlock : Bool
  hasScopeContract : Bool
  hasUnconstrainedRefine : Bool
  coreExportSlots : List Nat
  extensionPoints : List ExtPoint
deriving Repr, DecidableEq

/-- Structured authoring & composition contract rejections preventing Agent drift. -/
inductive StructuralError where
  | missingSiblingFacade
  | missingInterfaceManifest
  | redundantApiMiddlemanForbidden
  | mixedPlaneExportInInterface
  | reverseImportFacadeToInterface
  | missingCoreSchemaFile
  | missingCoreObjectsFile
  | missingCoreBuildScript
  | coreMissingCoreBlock
  | coreMissingScopeContract
  | undeclaredExtensionPointSlot (slot : Nat)
  | featureCannotDeclareCore
  | featureIdentityPathMismatch (expected actual : Nat)
  | unconstrainedRefineForbidden
  | policyDisallowsOverride (slot : Nat)
  | constantFieldOverrideForbidden (slot field : Nat)
deriving Repr, DecidableEq

/-- Check that every declared `extension-points:` slot exists in `core.exports`. -/
def checkExtPointsInExports (exports : List Nat) : List ExtPoint → Except StructuralError Unit
  | [] => .ok ()
  | ep :: rest =>
      if ep.slot ∈ exports then checkExtPointsInExports exports rest
      else .error (.undeclaredExtensionPointSlot ep.slot)

/-- Hard structural layout contract applied uniformly to Core & Feature directories. -/
def admitLayout (layout : ModuleLayout) : Except StructuralError Unit :=
  if !layout.hasSiblingFacade then .error .missingSiblingFacade
  else if !layout.hasInterfaceManifest then .error .missingInterfaceManifest
  else if layout.hasRedundantApiFile then .error .redundantApiMiddlemanForbidden
  else if layout.interfaceReexportsSibling then .error .mixedPlaneExportInInterface
  else if layout.siblingImportsInterface then .error .reverseImportFacadeToInterface
  else
    match layout.kind with
    | .core =>
        if !layout.hasCoreSchema then .error .missingCoreSchemaFile
        else if !layout.hasCoreObjects then .error .missingCoreObjectsFile
        else if !layout.hasBuildScript then .error .missingCoreBuildScript
        else .ok ()
    | .feature =>
        -- Features only implement functionality; zero Core role ceremony required.
        .ok ()

/-- Hard manifest contract separating Core Schema rules from Lean Feature rules. -/
def admitManifest (manifest : ModuleManifest) : Except StructuralError Unit :=
  if manifest.hasUnconstrainedRefine then .error .unconstrainedRefineForbidden
  else
    match manifest.kind with
    | .core =>
        if !manifest.hasCoreBlock then .error .coreMissingCoreBlock
        else if !manifest.hasScopeContract then .error .coreMissingScopeContract
        else checkExtPointsInExports manifest.coreExportSlots manifest.extensionPoints
    | .feature =>
        if manifest.hasCoreBlock then .error .featureCannotDeclareCore
        else if manifest.folderName != manifest.declaredIdentity then
          .error (.featureIdentityPathMismatch manifest.folderName manifest.declaredIdentity)
        else .ok ()

/-- Joint structural + manifest admission gate. -/
def admitModule (layout : ModuleLayout) (manifest : ModuleManifest) :
    Except StructuralError Unit :=
  match admitLayout layout with
  | .error e => .error e
  | .ok () => admitManifest manifest

/-- Composition verb distinguishing additive `extends:` from replacing `over:`/`override:`. -/
inductive CompositionVerb where
  | extend
  | over
deriving Repr, DecidableEq

/-- Enforce compatibility between composition verb (`over` vs `extend`) and Core's
declared `extension-points:` policy. -/
def checkVerbAgainstPolicy (points : List ExtPoint) (slot : Nat) (verb : CompositionVerb) :
    Except StructuralError ExtPolicy :=
  match policyOf points slot with
  | none => .error (.policyDisallowsOverride slot)
  | some pol =>
      match verb, pol with
      | .over, .override => .ok .override
      | .over, .merge => .ok .merge
      | .over, .append => .error (.policyDisallowsOverride slot)
      | .over, .union => .error (.policyDisallowsOverride slot)
      | .extend, p => .ok p

/-- Record field schema marking immutable `constant:` sub-fields under `'merge`. -/
structure RecordFieldSpec where
  field : Nat
  isConstant : Bool
deriving Repr, DecidableEq

def isConstantField (schema : List RecordFieldSpec) (f : Nat) : Bool :=
  match schema.find? (fun spec => spec.field == f) with
  | some spec => spec.isConstant
  | none => false

/-- Guarded `'merge` delta check refusing any write to a `constant:` Record field. -/
def checkMergeDelta (slot : Nat) (schema : List RecordFieldSpec) :
    List (Nat × Nat) → Except StructuralError Unit
  | [] => .ok ()
  | (field, _) :: rest =>
      if isConstantField schema field then
        .error (.constantFieldOverrideForbidden slot field)
      else
        checkMergeDelta slot schema rest

def applyGuardedMerge (slot : Nat) (schema : List RecordFieldSpec)
    (base delta : List (Nat × Nat)) : Except StructuralError (List (Nat × Nat)) :=
  match checkMergeDelta slot schema delta with
  | .error e => .error e
  | .ok () => .ok (mergeEntries base delta)

/-! ### Proved Anti-Agent Structural & Composition Invariants -/

/-- Omitting the sibling Plane A `<name>.ss` file is ALWAYS refused
for both Core and Feature directories. -/
theorem missing_sibling_facade_refused (layout : ModuleLayout) (manifest : ModuleManifest)
    (hMissing : layout.hasSiblingFacade = false) :
    admitModule layout manifest = .error .missingSiblingFacade := by
  simp [admitModule, admitLayout, hMissing]

/-- Every admitted module (Core OR Feature) has both its sibling
facade `<name>.ss` and cold `interface.ss`, with zero plane mixing or `api.ss`. -/
theorem admitted_module_has_sibling_facade (layout : ModuleLayout) (manifest : ModuleManifest)
    (hOk : admitModule layout manifest = .ok ()) :
    layout.hasSiblingFacade = true ∧
    layout.hasInterfaceManifest = true ∧
    layout.hasRedundantApiFile = false ∧
    layout.interfaceReexportsSibling = false ∧
    layout.siblingImportsInterface = false := by
  unfold admitModule admitLayout at hOk
  cases hSib : layout.hasSiblingFacade <;> simp [hSib] at hOk
  cases hIface : layout.hasInterfaceManifest <;> simp [hIface] at hOk
  cases hApi : layout.hasRedundantApiFile <;> simp [hApi] at hOk
  cases hMix : layout.interfaceReexportsSibling <;> simp [hMix] at hOk
  cases hRev : layout.siblingImportsInterface <;> simp [hRev] at hOk
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Every admitted normal (Core) module MUST have its Core Schema
(`types.ss`), `objects.ss`, `build.ss`, declarative `core:` block, and `scope-contract:`. -/
theorem core_module_requires_schema_and_core_decl (layout : ModuleLayout)
    (manifest : ModuleManifest)
    (hLayoutCore : layout.kind = .core) (hManifestCore : manifest.kind = .core)
    (hOk : admitModule layout manifest = .ok ()) :
    layout.hasCoreSchema = true ∧
    layout.hasCoreObjects = true ∧
    layout.hasBuildScript = true ∧
    manifest.hasCoreBlock = true ∧
    manifest.hasScopeContract = true ∧
    manifest.hasUnconstrainedRefine = false := by
  unfold admitModule admitLayout admitManifest at hOk
  cases hSib : layout.hasSiblingFacade <;> simp [hSib] at hOk
  cases hIface : layout.hasInterfaceManifest <;> simp [hIface] at hOk
  cases hApi : layout.hasRedundantApiFile <;> simp [hApi] at hOk
  cases hMix : layout.interfaceReexportsSibling <;> simp [hMix] at hOk
  cases hRev : layout.siblingImportsInterface <;> simp [hRev] at hOk
  rw [hLayoutCore] at hOk
  cases hSchema : layout.hasCoreSchema <;> simp [hSchema] at hOk
  cases hObj : layout.hasCoreObjects <;> simp [hObj] at hOk
  cases hBuild : layout.hasBuildScript <;> simp [hBuild] at hOk
  cases hRef : manifest.hasUnconstrainedRefine <;> simp [hRef] at hOk
  rw [hManifestCore] at hOk
  cases hCore : manifest.hasCoreBlock <;> simp [hCore] at hOk
  cases hScope : manifest.hasScopeContract <;> simp [hScope] at hOk
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem checkExtPointsInExports_mem (exports : List Nat) (points : List ExtPoint)
    (hOk : checkExtPointsInExports exports points = .ok ()) :
    ∀ ep ∈ points, ep.slot ∈ exports := by
  induction points with
  | nil => intro ep h; cases h
  | cons ep rest ih =>
      unfold checkExtPointsInExports at hOk
      by_cases hMem : ep.slot ∈ exports
      · simp only [hMem, ↓reduceIte] at hOk
        intro ep' hIn
        rcases List.mem_cons.mp hIn with rfl | hRest
        · exact hMem
        · exact ih hOk ep' hRest
      · simp [hMem] at hOk

/-- Every declared `extension-points:` slot on an admitted Core module
exists in `core.exports`. -/
theorem core_extension_point_must_exist_in_exports (layout : ModuleLayout)
    (manifest : ModuleManifest) (hManifestCore : manifest.kind = .core)
    (hOk : admitModule layout manifest = .ok ()) :
    ∀ ep ∈ manifest.extensionPoints, ep.slot ∈ manifest.coreExportSlots := by
  unfold admitModule at hOk
  cases hL : admitLayout layout with
  | error e => simp [hL] at hOk
  | ok u =>
      simp only [hL] at hOk
      unfold admitManifest at hOk
      cases hRef : manifest.hasUnconstrainedRefine <;> simp [hRef] at hOk
      rw [hManifestCore] at hOk
      cases hCore : manifest.hasCoreBlock <;> simp [hCore] at hOk
      cases hScope : manifest.hasScopeContract <;> simp [hScope] at hOk
      exact checkExtPointsInExports_mem manifest.coreExportSlots manifest.extensionPoints hOk

/-- A lean Feature sub-module with ZERO Core ceremony (`hasCoreSchema = false`,
`hasCoreObjects = false`, `hasBuildScript = false`, `hasCoreBlock = false`) is admitted
cleanly as long as it provides its sibling `<flag>.ss` facade and cold `interface.ss`. -/
theorem feature_needs_no_core_ceremony (flagId : Nat) :
    let layout : ModuleLayout :=
      { kind := .feature
        hasSiblingFacade := true
        hasInterfaceManifest := true
        hasCoreSchema := false
        hasCoreObjects := false
        hasBuildScript := false
        hasRedundantApiFile := false
        interfaceReexportsSibling := false
        siblingImportsInterface := false }
    let manifest : ModuleManifest :=
      { kind := .feature
        folderName := flagId
        declaredIdentity := flagId
        hasCoreBlock := false
        hasScopeContract := false
        hasUnconstrainedRefine := false
        coreExportSlots := []
        extensionPoints := [] }
    admitModule layout manifest = .ok () := by
  simp [admitModule, admitLayout, admitManifest]

/-- A Feature attempting to declare a `core:` block is rejected. -/
theorem feature_with_core_block_refused (layout : ModuleLayout) (manifest : ModuleManifest)
    (hLayoutOk : admitLayout layout = .ok ())
    (hFeat : manifest.kind = .feature)
    (hNoRefine : manifest.hasUnconstrainedRefine = false)
    (hHasCore : manifest.hasCoreBlock = true) :
    admitModule layout manifest = .error .featureCannotDeclareCore := by
  simp [admitModule, hLayoutOk, admitManifest, hNoRefine, hFeat, hHasCore]

/-- Unconstrained `refine:` callbacks are forbidden for both Core and Features. -/
theorem feature_with_refine_refused (layout : ModuleLayout) (manifest : ModuleManifest)
    (hLayoutOk : admitLayout layout = .ok ())
    (hRefine : manifest.hasUnconstrainedRefine = true) :
    admitModule layout manifest = .error .unconstrainedRefineForbidden := by
  simp [admitModule, hLayoutOk, admitManifest, hRefine]

/-- Applying `over:` / `override:` to a `'sealed`, `'append`, or `'union`
slot is unconditionally rejected with `policyDisallowsOverride`. -/
theorem over_on_non_overridable_slot_refused (points : List ExtPoint) (slot : Nat)
    (hNotOverridable : policyOf points slot = none ∨
      policyOf points slot = some .append ∨
      policyOf points slot = some .union) :
    checkVerbAgainstPolicy points slot .over = .error (.policyDisallowsOverride slot) := by
  rcases hNotOverridable with hNone | hApp | hUni
  · simp [checkVerbAgainstPolicy, hNone]
  · simp [checkVerbAgainstPolicy, hApp]
  · simp [checkVerbAgainstPolicy, hUni]

private theorem checkMergeDelta_no_constant (slot : Nat) (schema : List RecordFieldSpec)
    (delta : List (Nat × Nat))
    (hOk : checkMergeDelta slot schema delta = .ok ()) :
    ∀ f v, (f, v) ∈ delta → isConstantField schema f = false := by
  induction delta with
  | nil => intro f v h; cases h
  | cons pair rest ih =>
      rcases pair with ⟨f', v'⟩
      unfold checkMergeDelta at hOk
      cases hConst : isConstantField schema f' with
      | true => simp [hConst] at hOk
      | false =>
          simp only [hConst, Bool.false_eq_true, ↓reduceIte] at hOk
          intro f v hMem
          rcases List.mem_cons.mp hMem with hEq | hRest
          · injection hEq with hF _
            subst hF
            exact hConst
          · exact ih hOk f v hRest

/-- Under guarded `'merge`, every `constant:` field in Core's `Record`
schema retains its exact baseline value (cannot be overwritten by any Feature or Profile). -/
theorem constant_record_field_protected_under_merge (slot : Nat)
    (schema : List RecordFieldSpec) (base delta res : List (Nat × Nat))
    (hOk : applyGuardedMerge slot schema base delta = .ok res)
    (f : Nat) (hConst : isConstantField schema f = true) :
    alistGet res f = alistGet base f := by
  unfold applyGuardedMerge at hOk
  cases hCheck : checkMergeDelta slot schema delta with
  | error e => simp [hCheck] at hOk
  | ok u =>
      simp only [hCheck, Except.ok.injEq] at hOk
      subst hOk
      apply mergeEntries_preserves_untouched
      intro v hMem
      have hFalse := checkMergeDelta_no_constant slot schema delta hCheck f v hMem
      rw [hConst] at hFalse
      cases hFalse

/-! ### Constructive Agent-Drift Separation Theorems -/

/-- Constructive separation: without the mandatory sibling `<name>.ss` contract,
a directory lacking its sibling facade slips past a manifest-only check (forcing
consumers to reach into internal files), whereas `admitModule` rejects it statically. -/
theorem missing_sibling_allows_internal_path_drift :
    let layout : ModuleLayout :=
      { kind := .feature
        hasSiblingFacade := false
        hasInterfaceManifest := true
        hasCoreSchema := false
        hasCoreObjects := false
        hasBuildScript := false
        hasRedundantApiFile := false
        interfaceReexportsSibling := false
        siblingImportsInterface := false }
    let manifest : ModuleManifest :=
      { kind := .feature
        folderName := 5
        declaredIdentity := 5
        hasCoreBlock := false
        hasScopeContract := false
        hasUnconstrainedRefine := false
        coreExportSlots := []
        extensionPoints := [] }
    (admitManifest manifest = .ok ()) ∧
    (admitModule layout manifest = .error .missingSiblingFacade) := by
  exact ⟨rfl, rfl⟩

/-- Constructive separation: an unchecked `over:` applied directly to an `'append`
slot erases Core's baseline list `[1, 2]`, whereas `checkVerbAgainstPolicy` refuses
with `policyDisallowsOverride`. -/
theorem unchecked_over_corrupts_append_slot :
    let points : List ExtPoint := [{ slot := 3, policy := .append }]
    let core : Scope := { slots := [(3, .seq [1, 2])] }
    let uncheckedOver := alistSet core.slots 3 (.seq [9])
    (alistGet uncheckedOver 3 = some (.seq [9])) ∧
    (alistGet core.slots 3 = some (.seq [1, 2])) ∧
    (checkVerbAgainstPolicy points 3 .over = .error (.policyDisallowsOverride 3)) := by
  exact ⟨rfl, rfl, rfl⟩

end YuanxuProof.ModuleSystem.Authoring.StructuralContracts
