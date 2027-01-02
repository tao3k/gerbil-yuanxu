-- SPDX-FileCopyrightText: 2026 tao3k team and Contributors
--
-- SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

import YuanxuProof.ModuleSystem.Building.InterfaceRoots

/-! Formal model and verification of Yuanxu's Dual-Plane Module Architecture,
Feature-Owned Build Targets, Boolean Tag Slicing, Hard Forbidden-Tag Closure
Fence, and Two-Stage Profiles (`assembly:` vs `runtime:`).

Connects directly to `YuanxuProof.ModuleSystem.Building.InterfaceRoots` and
`YuanxuProof.ModuleSystem.Graph.TestAdmission.Demanded`.

Key invariants proved (with zero `sorryAx` and zero `native_decide`):
- Cold-Plane Isolation (`cold_manifest_disjoint_from_facade`): cold `interface.ss`
  discovery never evaluates Plane A `<mod>.ss` facades or heavy engines.
- Dual-Plane Selection (`dual_plane_selection_projects_both`): selecting a Core
  module projects BOTH its Plane B manifest and its Plane A sibling facade.
- Withdrawal & Profile-Veto FFI Pruning (`withdrawal_prunes_exclusive_feature_ffi`,
  `profile_veto_prunes_build_targets`): withdrawing `-flag` removes all exclusive
  Feature source & FFI targets (`features/<flag>/build.ss`) from `std-make-spec`.
- Exact Boolean Tag Slicing (`tag_slice_dep_closed`, `tag_slice_no_unrelated_module`):
  `makeSpec(G, Q)` is closed under transitive dependencies and contains nothing
  outside `closure(filter(Q, G))`.
- Hard Forbidden-Tag Fence (`forbid_tags_fence_sound`): when `forbidTags = some E`,
  no admitted module in the transitive build closure matches `E`.
- Zero-Recompilation Runtime Overlays (`runtime_stage_preserves_make_spec`):
  mutating ONLY a Profile's `runtime:` stage leaves `std-make-spec` identical.
- Constructive Separations (`merged_plane_breaks_cold_isolation`,
  `core_leaked_ffi_breaks_withdrawal_pruning`,
  `root_only_tag_negation_leaks_forbidden_dep`). -/

namespace YuanxuProof.ModuleSystem.Building.DualPlaneSlicing

open YuanxuProof.ModuleSystem.Graph.TestAdmission

/-- Feature-owned build unit (fractal sub-module under `modules/<name>/features/<flag>/`). -/
structure FeatureBuildUnit where
  flag : Nat
  coldManifest : Nat
  staticFacade : Option Nat
  buildTargets : List Nat
  implies : List Nat
deriving Repr, DecidableEq

/-- Dual-plane Core module descriptor. Plane B (`coldManifest`) is strictly separate
from Plane A (`staticFacade`) and Feature-owned sub-modules (`features`). -/
structure DualPlaneModule where
  id : Nat
  coldManifest : Nat
  staticFacade : Option Nat
  coreBuildTargets : List Nat
  tags : List Nat
  deps : List Nat
  features : List FeatureBuildUnit
deriving Repr, DecidableEq

/-- Composable Boolean tag query algebra over cold `tags:`. -/
inductive TagExpr where
  | atom (tag : Nat)
  | and (left right : TagExpr)
  | or (left right : TagExpr)
  | not (inner : TagExpr)
deriving Repr, DecidableEq

def evalTagExpr (tags : List Nat) : TagExpr → Bool
  | .atom t => decide (t ∈ tags)
  | .and l r => evalTagExpr tags l && evalTagExpr tags r
  | .or l r => evalTagExpr tags l || evalTagExpr tags r
  | .not inner => !(evalTagExpr tags inner)

/-- Stage 1 (Assembly): build-time selector driving `std-make-spec` & CAS slicing. -/
structure AssemblyStage where
  selectTags : TagExpr
  forbidTags : Option TagExpr
  enabledFlags : List (Nat × Nat)
  withdrawnFlags : List (Nat × Nat)
deriving Repr, DecidableEq

/-- Stage 2 (Runtime): zero-recompilation scope overlay applied after compilation. -/
structure RuntimeStage where
  overrides : List (Nat × Nat)
  contracts : List Nat
deriving Repr, DecidableEq

/-- Factorized Two-Stage Profile separating build slicing from runtime overlays. -/
structure TwoStageProfile where
  assembly : AssemblyStage
  runtime : RuntimeStage
deriving Repr, DecidableEq

inductive BuildSliceError where
  | excludedDependencyViolation (moduleId : Nat)
deriving Repr, DecidableEq

/-- Lookup a module descriptor by id. -/
def findModule (graph : List DualPlaneModule) (mid : Nat) : Option DualPlaneModule :=
  graph.find? fun m => m.id == mid

/-- Cold module dependency adjacency over module ids. -/
def moduleDeps (graph : List DualPlaneModule) (mid : Nat) : List Nat :=
  match findModule graph mid with
  | some m => m.deps
  | none => []

/-- Modules matching `selectTags` (excluding those directly matching `forbidTags`). -/
def matchedRoots (graph : List DualPlaneModule) (asm : AssemblyStage) : List Nat :=
  (graph.filter fun m =>
    let selected := evalTagExpr m.tags asm.selectTags
    let forbidden :=
      match asm.forbidTags with
      | some fExpr => evalTagExpr m.tags fExpr
      | none => false
    selected && !forbidden).map (·.id)

/-- One step of transitive module-dependency closure. -/
def depClosureStep (graph : List DualPlaneModule) (selected : List Nat) : List Nat :=
  let extra :=
    selected.flatMap fun mid =>
      (moduleDeps graph mid).filter fun dep => decide (dep ∉ selected)
  selected ++ extra

def depClosure (graph : List DualPlaneModule) : Nat → List Nat → List Nat
  | 0, selected => selected
  | fuel + 1, selected => depClosure graph fuel (depClosureStep graph selected)

/-- Withdrawal-fenced active feature flags for a single Core module. -/
def activeFeatureStep (m : DualPlaneModule) (withdrawn : List (Nat × Nat))
    (active : List Nat) : List Nat :=
  let extra :=
    m.features.flatMap fun f =>
      if f.flag ∈ active then
        f.implies.filter fun y =>
          decide ((m.id, y) ∉ withdrawn) && decide (y ∉ active)
      else
        []
  active ++ extra

def activeFeaturesFor (m : DualPlaneModule) (asm : AssemblyStage) (fuel : Nat) : List Nat :=
  let seed :=
    (m.features.filter fun f =>
      decide ((m.id, f.flag) ∈ asm.enabledFlags) &&
      decide ((m.id, f.flag) ∉ asm.withdrawnFlags)).map (·.flag)
  let rec go : Nat → List Nat → List Nat
    | 0, acc => acc
    | n + 1, acc => go n (activeFeatureStep m asm.withdrawnFlags acc)
  go fuel seed

theorem activeFeatureStep_disjoint_withdrawn (m : DualPlaneModule)
    (withdrawn : List (Nat × Nat)) (active : List Nat)
    (hInv : ∀ f, (m.id, f) ∈ withdrawn → f ∉ active) :
    ∀ f, (m.id, f) ∈ withdrawn → f ∉ activeFeatureStep m withdrawn active := by
  intro f hW hMem
  unfold activeFeatureStep at hMem
  rcases List.mem_append.mp hMem with hOld | hNew
  · exact hInv f hW hOld
  · obtain ⟨feat, _, hInFeat⟩ := List.mem_flatMap.mp hNew
    by_cases hAct : feat.flag ∈ active
    · simp only [hAct, ↓reduceIte, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hInFeat
      exact hInFeat.2.1 hW
    · simp [hAct] at hInFeat

theorem activeFeaturesFor_disjoint_withdrawn (m : DualPlaneModule) (asm : AssemblyStage)
    (fuel flag : Nat) (hWithdrawn : (m.id, flag) ∈ asm.withdrawnFlags) :
    flag ∉ activeFeaturesFor m asm fuel := by
  unfold activeFeaturesFor
  dsimp only
  have hSeed : ∀ f, (m.id, f) ∈ asm.withdrawnFlags →
      f ∉ (m.features.filter fun feat =>
        decide ((m.id, feat.flag) ∈ asm.enabledFlags) &&
        decide ((m.id, feat.flag) ∉ asm.withdrawnFlags)).map (·.flag) := by
    intro f hW hMem
    obtain ⟨feat, hFilt, hEq⟩ := List.mem_map.mp hMem
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hFilt
    subst hEq
    exact hFilt.2.2 hW
  have hGo : ∀ (n : Nat) (acc : List Nat),
      (∀ f, (m.id, f) ∈ asm.withdrawnFlags → f ∉ acc) →
      ∀ f, (m.id, f) ∈ asm.withdrawnFlags → f ∉ activeFeaturesFor.go m asm n acc := by
    intro n
    induction n with
    | zero => intro acc hInv; exact hInv
    | succ k ih =>
        intro acc hInv
        exact ih (activeFeatureStep m asm.withdrawnFlags acc)
          (activeFeatureStep_disjoint_withdrawn m asm.withdrawnFlags acc hInv)
  exact hGo fuel _ hSeed flag hWithdrawn

/-- Build targets projected by a single Core module (Plane B + optional Plane A + Core targets). -/
def coreTargets (m : DualPlaneModule) : List Nat :=
  m.coldManifest :: (m.staticFacade.toList ++ m.coreBuildTargets)

/-- Build targets projected by one active Feature sub-module (Plane B + optional Plane A + FFI/build). -/
def featureTargets (f : FeatureBuildUnit) : List Nat :=
  f.coldManifest :: (f.staticFacade.toList ++ f.buildTargets)

/-- All build targets contributed by a selected Core module and its active Features. -/
def moduleMakeTargets (m : DualPlaneModule) (asm : AssemblyStage) (featureFuel : Nat) :
    List Nat :=
  let activeFlags := activeFeaturesFor m asm featureFuel
  coreTargets m ++
    (m.features.filter fun f => decide (f.flag ∈ activeFlags)).flatMap featureTargets

/-- Hard boundary fence verifying that NO module in the transitive build closure matches
`forbidTags`. -/
def checkForbidFence (graph : List DualPlaneModule) (forbidTags : Option TagExpr)
    (closure : List Nat) : Except BuildSliceError Unit :=
  match forbidTags with
  | none => .ok ()
  | some fExpr =>
      match closure.find? fun mid =>
        match findModule graph mid with
        | some m => evalTagExpr m.tags fExpr
        | none => false
      with
      | some badId => .error (.excludedDependencyViolation badId)
      | none => .ok ()

/-- Full `std-make-spec` projection driven solely by `profile.assembly`. -/
def compileMakeSpec (graph : List DualPlaneModule) (profile : TwoStageProfile)
    (depFuel featureFuel : Nat) : Except BuildSliceError (List Nat) :=
  let asm := profile.assembly
  let roots := matchedRoots graph asm
  let closure := depClosure graph depFuel roots
  match checkForbidFence graph asm.forbidTags closure with
  | .error e => .error e
  | .ok () =>
      .ok (closure.flatMap fun mid =>
        match findModule graph mid with
        | some m => moduleMakeTargets m asm featureFuel
        | none => [])

/-! ### Cold-Plane Isolation (`#inv-dual-plane-pruning`, Part A) -/

/-- If cold `interface.ss` manifests have no compiler/loader edges into a Plane A
facade or heavy engine node `heavy`, then cold discovery over `coldRoots` NEVER
demands `heavy` (`Demanded` from `InterfaceRoots.lean`). -/
theorem cold_manifest_disjoint_from_facade (coldDeps : Nat → List Nat)
    (coldRoots : List Nat) (heavy : Nat)
    (hNotRoot : heavy ∉ coldRoots)
    (hNoEdge : ∀ parent, heavy ∉ coldDeps parent) :
    ¬ Demanded coldDeps coldRoots heavy := by
  intro hDem
  cases hDem with
  | root _ hMem => exact hNotRoot hMem
  | dependency parent _ _ hEdge => exact hNoEdge parent hEdge

/-! ### Dual-Plane Selection (`#inv-dual-plane-pruning`, Part B) -/

theorem dual_plane_selection_projects_both (m : DualPlaneModule) (asm : AssemblyStage)
    (featureFuel facade : Nat) (hFacade : m.staticFacade = some facade) :
    m.coldManifest ∈ moduleMakeTargets m asm featureFuel ∧
    facade ∈ moduleMakeTargets m asm featureFuel := by
  unfold moduleMakeTargets coreTargets
  rw [hFacade]
  constructor
  · exact List.mem_append_left _ List.mem_cons_self
  · apply List.mem_append_left
    apply List.mem_cons_of_mem
    exact List.mem_append_left _ List.mem_cons_self

/-! ### Withdrawal & Profile-Veto FFI Pruning (`#inv-dual-plane-pruning`, `#inv-profile-veto-prunes`) -/

/-- Withdrawing `(m.id, flag)` removes any build/FFI target `target` exclusive to
that Feature sub-module (not in Core and not in any non-withdrawn Feature), even when
another Feature `implies:` it. -/
theorem withdrawal_prunes_exclusive_feature_ffi (m : DualPlaneModule)
    (asm : AssemblyStage) (featureFuel flag target : Nat)
    (hWithdrawn : (m.id, flag) ∈ asm.withdrawnFlags)
    (hNotCore : target ∉ coreTargets m)
    (hExclusive : ∀ f ∈ m.features, target ∈ featureTargets f → f.flag = flag) :
    target ∉ moduleMakeTargets m asm featureFuel := by
  intro hMem
  unfold moduleMakeTargets at hMem
  rcases List.mem_append.mp hMem with hCore | hFeat
  · exact hNotCore hCore
  · obtain ⟨f, hFilt, hInT⟩ := List.mem_flatMap.mp hFeat
    simp only [List.mem_filter, decide_eq_true_eq] at hFilt
    have hFlagEq : f.flag = flag := hExclusive f hFilt.1 hInT
    rw [hFlagEq] at hFilt
    exact activeFeaturesFor_disjoint_withdrawn m asm featureFuel flag hWithdrawn hFilt.2

/-- Global version over `compileMakeSpec`: a Profile's assembly `-flag` veto removes
an exclusive Feature source/FFI target from the entire compiled `std-make-spec`. -/
theorem profile_veto_prunes_build_targets (graph : List DualPlaneModule)
    (profile : TwoStageProfile) (depFuel featureFuel target : Nat)
    (spec : List Nat) (hOk : compileMakeSpec graph profile depFuel featureFuel = .ok spec)
    (hExclusiveToVetoed : ∀ m ∈ graph,
      target ∉ coreTargets m ∧
      ∀ f ∈ m.features, target ∈ featureTargets f → (m.id, f.flag) ∈ profile.assembly.withdrawnFlags) :
    target ∉ spec := by
  unfold compileMakeSpec at hOk
  dsimp only at hOk
  cases hFence : checkForbidFence graph profile.assembly.forbidTags
      (depClosure graph depFuel (matchedRoots graph profile.assembly)) with
  | error e => simp [hFence] at hOk
  | ok u =>
      simp only [hFence, Except.ok.injEq] at hOk
      subst hOk
      intro hMem
      obtain ⟨mid, _, hInMid⟩ := List.mem_flatMap.mp hMem
      cases hFind : findModule graph mid with
      | none => simp [hFind] at hInMid
      | some m =>
          simp only [hFind] at hInMid
          have hmInGraph : m ∈ graph := List.mem_of_find?_eq_some hFind
          obtain ⟨hNotCore, hFeatVeto⟩ := hExclusiveToVetoed m hmInGraph
          unfold moduleMakeTargets at hInMid
          rcases List.mem_append.mp hInMid with hC | hF
          · exact hNotCore hC
          · obtain ⟨f, hFilt, hInT⟩ := List.mem_flatMap.mp hF
            simp only [List.mem_filter, decide_eq_true_eq] at hFilt
            have hW := hFeatVeto f hFilt.1 hInT
            exact activeFeaturesFor_disjoint_withdrawn m profile.assembly featureFuel f.flag hW hFilt.2

/-! ### Exact Boolean Tag Slicing (`#inv-tag-slice-closed`) -/

theorem depClosureStep_within_demanded (graph : List DualPlaneModule)
    (roots selected : List Nat)
    (hSub : ∀ x ∈ selected, Demanded (moduleDeps graph) roots x) :
    ∀ x ∈ depClosureStep graph selected, Demanded (moduleDeps graph) roots x := by
  intro x hx
  unfold depClosureStep at hx
  rcases List.mem_append.mp hx with hOld | hNew
  · exact hSub x hOld
  · obtain ⟨parent, hParent, hFilt⟩ := List.mem_flatMap.mp hNew
    simp only [List.mem_filter, decide_eq_true_eq] at hFilt
    exact Demanded.dependency parent x (hSub parent hParent) hFilt.1

theorem depClosure_within_demanded (graph : List DualPlaneModule)
    (roots selected : List Nat) (fuel : Nat)
    (hSub : ∀ x ∈ selected, Demanded (moduleDeps graph) roots x) :
    ∀ x ∈ depClosure graph fuel selected, Demanded (moduleDeps graph) roots x := by
  induction fuel generalizing selected with
  | zero => exact hSub
  | succ n ih =>
      exact ih (depClosureStep graph selected)
        (depClosureStep_within_demanded graph roots selected hSub)

/-- Every module included by `depClosure` over `matchedRoots` is genuinely demanded
from some module matching `selectTags` — zero unrelated modules enter `std-make-spec`. -/
theorem tag_slice_no_unrelated_module (graph : List DualPlaneModule)
    (asm : AssemblyStage) (fuel mid : Nat)
    (hMem : mid ∈ depClosure graph fuel (matchedRoots graph asm)) :
    Demanded (moduleDeps graph) (matchedRoots graph asm) mid := by
  apply depClosure_within_demanded graph (matchedRoots graph asm) (matchedRoots graph asm) fuel
  · intro r hr
    exact Demanded.root r hr
  · exact hMem

/-- At a fixed point of `depClosure` (one additional step adds nothing new), the tag
slice is strictly closed under transitive dependencies. -/
theorem tag_slice_dep_closed (graph : List DualPlaneModule)
    (asm : AssemblyStage) (fuel : Nat)
    (hFixed : depClosureStep graph (depClosure graph fuel (matchedRoots graph asm)) =
      depClosure graph fuel (matchedRoots graph asm))
    (parent child : Nat)
    (hParent : parent ∈ depClosure graph fuel (matchedRoots graph asm))
    (hDep : child ∈ moduleDeps graph parent) :
    child ∈ depClosure graph fuel (matchedRoots graph asm) := by
  by_cases hIn : child ∈ depClosure graph fuel (matchedRoots graph asm)
  · exact hIn
  · exfalso
    have hInStep : child ∈ depClosureStep graph (depClosure graph fuel (matchedRoots graph asm)) := by
      unfold depClosureStep
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      exact ⟨parent, hParent, List.mem_filter.mpr ⟨hDep, by simp [hIn]⟩⟩
    rw [hFixed] at hInStep
    exact hIn hInStep

/-! ### Hard Forbidden-Tag Closure Fence -/

/-- When `forbidTags = some fExpr` and `compileMakeSpec` succeeds, NO module in the
transitive build closure matches `fExpr`. -/
theorem forbid_tags_fence_sound (graph : List DualPlaneModule)
    (profile : TwoStageProfile) (fExpr : TagExpr) (depFuel featureFuel : Nat)
    (spec : List Nat)
    (hForbid : profile.assembly.forbidTags = some fExpr)
    (hOk : compileMakeSpec graph profile depFuel featureFuel = .ok spec)
    (mid : Nat) (m : DualPlaneModule)
    (hInClosure : mid ∈ depClosure graph depFuel (matchedRoots graph profile.assembly))
    (hFind : findModule graph mid = some m) :
    evalTagExpr m.tags fExpr = false := by
  unfold compileMakeSpec at hOk
  dsimp only at hOk
  unfold checkForbidFence at hOk
  rw [hForbid] at hOk
  cases hCheck : (depClosure graph depFuel (matchedRoots graph profile.assembly)).find?
      (fun id => match findModule graph id with | some m => evalTagExpr m.tags fExpr | none => false) with
  | some badId =>
      simp [hCheck] at hOk
  | none =>
      have hPred := List.find?_eq_none.mp hCheck mid hInClosure
      simp only [hFind, Bool.not_eq_true] at hPred
      exact hPred

/-! ### Zero-Recompilation Runtime Overlays (`#inv-runtime-preserves-make-spec`) -/

/-- Mutating ONLY a Profile's `runtime:` stage leaves `std-make-spec` strictly identical,
proving zero-recompilation runtime overlays. -/
theorem runtime_stage_preserves_make_spec (graph : List DualPlaneModule)
    (p1 p2 : TwoStageProfile) (depFuel featureFuel : Nat)
    (hSameAssembly : p1.assembly = p2.assembly) :
    compileMakeSpec graph p1 depFuel featureFuel =
      compileMakeSpec graph p2 depFuel featureFuel := by
  unfold compileMakeSpec
  rw [hSameAssembly]

/-! ### Constructive Separation Theorems (Why Naive Designs Fail) -/

/-- Constructive separation: if Plane A and Plane B are merged (so `interface.ss`
imports a heavy engine node `99`), cold discovery over `[1]` immediately demands `99`,
whereas separated Plane B (`coldDeps 1 = []`) strictly isolates `99`. -/
theorem merged_plane_breaks_cold_isolation :
    let mergedDeps : Nat → List Nat := fun n => if n == 1 then [99] else []
    let coldDeps : Nat → List Nat := fun _ => []
    Demanded mergedDeps [1] 99 ∧ ¬ Demanded coldDeps [1] 99 := by
  dsimp only
  constructor
  · exact Demanded.dependency 1 99 (Demanded.root 1 List.mem_cons_self) (by simp)
  · exact cold_manifest_disjoint_from_facade (fun _ => []) [1] 99 (by decide) (by intro p; simp)

/-- Constructive separation (empirical `sandbox/build.ss` FFI leak):
if Feature `nono` (flag `10`)'s C-FFI target (`777`) is leaked into Core's `coreBuildTargets`
instead of Feature-owned `buildTargets`, withdrawing `-nono` FAILS to prune `777`,
whereas Yuanxu's Feature-owned `features/nono/build.ss` prunes `777` cleanly. -/
theorem core_leaked_ffi_breaks_withdrawal_pruning :
    let nonoFeat : FeatureBuildUnit :=
      { flag := 10, coldManifest := 101, staticFacade := some 102, buildTargets := [777], implies := [] }
    let leakedCore : DualPlaneModule :=
      { id := 1, coldManifest := 11, staticFacade := some 12,
        coreBuildTargets := [777], tags := [1], deps := [], features := [nonoFeat] }
    let cleanCore : DualPlaneModule :=
      { id := 1, coldManifest := 11, staticFacade := some 12,
        coreBuildTargets := [], tags := [1], deps := [], features := [nonoFeat] }
    let asm : AssemblyStage :=
      { selectTags := .atom 1, forbidTags := none, enabledFlags := [], withdrawnFlags := [(1, 10)] }
    (777 ∈ moduleMakeTargets leakedCore asm 2) ∧
    (777 ∉ moduleMakeTargets cleanCore asm 2) := by
  decide

/-- Constructive separation: implementing `exclude-tags` naively as root-only
`(and select (not forbid))` silently leaks a forbidden dependency `B` (tagged `docker = 2`)
required by root `A` (tagged `agent = 1`), whereas Yuanxu's closure fence rejects it
with `excludedDependencyViolation 2`. -/
theorem root_only_tag_negation_leaks_forbidden_dep :
    let modA : DualPlaneModule :=
      { id := 1, coldManifest := 11, staticFacade := none,
        coreBuildTargets := [100], tags := [1], deps := [2], features := [] }
    let modB : DualPlaneModule :=
      { id := 2, coldManifest := 21, staticFacade := none,
        coreBuildTargets := [200], tags := [2], deps := [], features := [] }
    let graph := [modA, modB]
    let naiveProfile : TwoStageProfile :=
      { assembly := { selectTags := .and (.atom 1) (.not (.atom 2)),
                      forbidTags := none, enabledFlags := [], withdrawnFlags := [] }
        runtime := { overrides := [], contracts := [] } }
    let fencedProfile : TwoStageProfile :=
      { assembly := { selectTags := .atom 1,
                      forbidTags := some (.atom 2), enabledFlags := [], withdrawnFlags := [] }
        runtime := { overrides := [], contracts := [] } }
    (compileMakeSpec graph naiveProfile 2 1 = .ok [11, 100, 21, 200]) ∧
    (compileMakeSpec graph fencedProfile 2 1 = .error (.excludedDependencyViolation 2)) := by
  exact ⟨rfl, rfl⟩

end YuanxuProof.ModuleSystem.Building.DualPlaneSlicing
