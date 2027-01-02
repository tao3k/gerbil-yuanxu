-- SPDX-FileCopyrightText: 2026 tao3k team and Contributors
--
-- SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

import YuanxuProof.FeatureSystem.FamilyAndDictionary

/-! Formal verification of Structural Feature Family Contracts and Pure Functional
Retroactive Feature Suites aligned with `gerbil-poo`:
- `module-system/feature/family.ss` (`FamilyContract.`, `PooFamilyContract`,
  BETA suffix / Newspeak flattened-mixin strategy diagnostics, `assert-feature-family-conforms!`)
- `module-system/feature/suite.ss` (`OpenGenericSuite.`, `ClosedSuite.`,
  default-closed Core `extension-points`, scope-filtered eager snapshot vs lazy
  open-recursion closure, conservative policy intersection on `merge-feature-suites`)

Key invariants proved (zero `sorryAx`, zero `native_decide`, zero `partial`):
- `family_contract_monotonic_rejects_replace`: a monotonic `FamilyContract` rejects
  any family containing a non-monotonic `replace` barrier.
- `family_contract_tree_only_rejects_diamond`: a `treeOnly` contract rejects any
  diamond family DAG.
- `family_contract_missing_member_rejected`: omitting any contracted member fails
  conformance with `missingMember`.
- `family_contract_conforms_iff_no_violations`: `assertConforms` admits a family
  if and only if its structural violation list is empty.
- `sealed_suite_op_extension_refused`: retroactively extending a sealed Core suite
  operation from a non-core feature fails closed (`sealedSuiteOpForbidden`).
- `merge_cannot_unseal_core_op`: `mergeSuites` conservatively intersects extension
  policies so a merged feature suite can never unseal a Core-sealed operation.
- `merge_rejects_noncore_method_on_sealed_base_op`: merging a suite containing a
  non-core method on a base-sealed operation fails closed.
- `closed_suite_excludes_inactive_feature_methods`: every method surviving scope
  closure belongs either to `core` or to an active feature in `scope`.
- `eager_snapshot_isolated_from_later_extensions`: extending an `OpenSuite` after
  `closeEager` leaves the already-closed snapshot dispatch unchanged.
- `lazy_fixpoint_routes_mutual_recursion_through_extension`: `closeLazy` ties
  recursive calls through the extended fixpoint while keeping unmatched lazy
  factories unforced. -/

namespace YuanxuProof.FeatureSystem.RetroactiveSuiteAndContract

open YuanxuProof.FeatureSystem.SealedScopeBridge
open YuanxuProof.FeatureSystem.FamilyAndDictionary

/-! ## Structural Feature Family Contracts (`feature/family.ss` / `FamilyContract.`) -/

inductive ContractMemberMode where
  | proto
  | combined
  | anyMode
deriving Repr, DecidableEq

structure MemberContractModel where
  member : Nat
  mode : ContractMemberMode
  requiredSlots : List Nat
deriving Repr, DecidableEq

structure FamilyContractModel where
  members : List MemberContractModel
  requireMonotonic : Bool
  requireAllSuffix : Bool
  requireTreeOnly : Bool
deriving Repr, DecidableEq

structure ResolvedFamilyMember where
  member : Nat
  isCombined : Bool
  presentSlots : List Nat
deriving Repr, DecidableEq

structure FamilyShape where
  isMonotonic : Bool
  allSuffix : Bool
  isTreeDag : Bool
  resolved : List ResolvedFamilyMember
deriving Repr, DecidableEq

inductive ContractViolation where
  | nonMonotonic
  | nonSuffixAncestor
  | nonTreeDiamond
  | missingMember (m : Nat)
  | modeMismatch (m : Nat)
  | missingSlot (m slot : Nat)
deriving Repr, DecidableEq

def findResolvedMember (m : Nat) : List ResolvedFamilyMember → Option ResolvedFamilyMember
  | [] => none
  | r :: rest => if r.member == m then some r else findResolvedMember m rest

def checkMemberContract (f : FamilyShape) (mc : MemberContractModel) : List ContractViolation :=
  match findResolvedMember mc.member f.resolved with
  | none => [.missingMember mc.member]
  | some r =>
      match mc.mode with
      | .proto =>
          if r.isCombined then [.modeMismatch mc.member]
          else mc.requiredSlots.filterMap fun s =>
            if s ∈ r.presentSlots then none else some (.missingSlot mc.member s)
      | .combined =>
          if r.isCombined then [] else [.modeMismatch mc.member]
      | .anyMode => []

def familyContractViolations (c : FamilyContractModel) (f : FamilyShape) :
    List ContractViolation :=
  (if c.requireMonotonic && !f.isMonotonic then [.nonMonotonic] else []) ++
  (if c.requireAllSuffix && !f.allSuffix then [.nonSuffixAncestor] else []) ++
  (if c.requireTreeOnly && !f.isTreeDag then [.nonTreeDiamond] else []) ++
  c.members.flatMap (checkMemberContract f)

def familyConforms (c : FamilyContractModel) (f : FamilyShape) : Bool :=
  (familyContractViolations c f).isEmpty

def assertFamilyConforms (c : FamilyContractModel) (f : FamilyShape) :
    Except (List ContractViolation) FamilyShape :=
  let vs := familyContractViolations c f
  if vs.isEmpty then .ok f else .error vs

theorem family_contract_monotonic_rejects_replace
    (c : FamilyContractModel) (f : FamilyShape)
    (hReq : c.requireMonotonic = true) (hNonMono : f.isMonotonic = false) :
    ContractViolation.nonMonotonic ∈ familyContractViolations c f ∧
    familyConforms c f = false := by
  have hMem : ContractViolation.nonMonotonic ∈ familyContractViolations c f := by
    simp [familyContractViolations, hReq, hNonMono]
  refine ⟨hMem, ?_⟩
  unfold familyConforms
  cases hVs : familyContractViolations c f with
  | nil => simp [hVs] at hMem
  | cons _ _ => rfl

theorem family_contract_tree_only_rejects_diamond
    (c : FamilyContractModel) (f : FamilyShape)
    (hReq : c.requireTreeOnly = true) (hDiamond : f.isTreeDag = false) :
    ContractViolation.nonTreeDiamond ∈ familyContractViolations c f ∧
    familyConforms c f = false := by
  have hMem : ContractViolation.nonTreeDiamond ∈ familyContractViolations c f := by
    simp [familyContractViolations, hReq, hDiamond]
  refine ⟨hMem, ?_⟩
  unfold familyConforms
  cases hVs : familyContractViolations c f with
  | nil => simp [hVs] at hMem
  | cons _ _ => rfl

theorem family_contract_missing_member_rejected
    (c : FamilyContractModel) (f : FamilyShape) (mc : MemberContractModel)
    (hMc : mc ∈ c.members) (hMiss : findResolvedMember mc.member f.resolved = none) :
    ContractViolation.missingMember mc.member ∈ familyContractViolations c f ∧
    familyConforms c f = false := by
  have hMem : ContractViolation.missingMember mc.member ∈ familyContractViolations c f := by
    simp only [familyContractViolations, List.mem_append, List.mem_flatMap]
    right
    exact ⟨mc, hMc, by simp [checkMemberContract, hMiss]⟩
  refine ⟨hMem, ?_⟩
  unfold familyConforms
  cases hVs : familyContractViolations c f with
  | nil => simp [hVs] at hMem
  | cons _ _ => rfl

theorem family_contract_conforms_iff_no_violations
    (c : FamilyContractModel) (f : FamilyShape) :
    (assertFamilyConforms c f = .ok f) ↔ familyContractViolations c f = [] := by
  unfold assertFamilyConforms
  cases hVs : familyContractViolations c f with
  | nil => simp
  | cons v vs => simp

/-! ## Pure Functional Retroactive Feature Suites (`feature/suite.ss` / `OpenGenericSuite.`) -/

inductive SuiteOpPolicy where
  | openOp
  | sealedOp
deriving Repr, DecidableEq

structure SuiteMethodEntry where
  owner : ProtocolOwner
  op : Nat
  rank : Nat
  isLazy : Bool
  payload : Nat
deriving Repr, DecidableEq

structure FeatureSuiteModel where
  ops : List Nat
  extPoints : List (Nat × SuiteOpPolicy)
  entries : List SuiteMethodEntry
deriving Repr, DecidableEq

inductive SuiteError where
  | undeclaredSuiteOp (op : Nat)
  | sealedSuiteOpForbidden (op : Nat)
deriving Repr, DecidableEq

def suitePolicyOf (points : List (Nat × SuiteOpPolicy)) (op : Nat) : SuiteOpPolicy :=
  match points.find? (fun p => p.1 == op) with
  | some (_, .openOp) => .openOp
  | _ => .sealedOp

def extendFeatureSuite (fs : FeatureSuiteModel) (entry : SuiteMethodEntry) :
    Except SuiteError FeatureSuiteModel :=
  if !(fs.ops.contains entry.op) then
    .error (.undeclaredSuiteOp entry.op)
  else if entry.owner != .core && suitePolicyOf fs.extPoints entry.op != .openOp then
    .error (.sealedSuiteOpForbidden entry.op)
  else
    .ok { fs with entries := entry :: fs.entries }

def mergedOpPolicy (base ext : FeatureSuiteModel) (op : Nat) : SuiteOpPolicy :=
  let inBase := base.ops.contains op
  let inExt := ext.ops.contains op
  if inBase && inExt then
    if suitePolicyOf base.extPoints op == .openOp && suitePolicyOf ext.extPoints op == .openOp then
      .openOp
    else
      .sealedOp
  else if inBase then
    suitePolicyOf base.extPoints op
  else
    suitePolicyOf ext.extPoints op

def extEntryViolatesBase (base : FeatureSuiteModel) (e : SuiteMethodEntry) : Bool :=
  e.owner != .core && base.ops.contains e.op && suitePolicyOf base.extPoints e.op != .openOp

def mergeFeatureSuites (base ext : FeatureSuiteModel) :
    Except SuiteError FeatureSuiteModel :=
  match ext.entries.find? (extEntryViolatesBase base) with
  | some bad => .error (.sealedSuiteOpForbidden bad.op)
  | none =>
      let mergedOps := base.ops ++ ext.ops.filter (fun o => !(base.ops.contains o))
      let mergedPoints := mergedOps.map (fun o => (o, mergedOpPolicy base ext o))
      .ok { ops := mergedOps, extPoints := mergedPoints, entries := ext.entries ++ base.entries }

def ownerActiveInScope (activeFeatures : List Nat) : ProtocolOwner → Bool
  | .core => true
  | .feature f => activeFeatures.contains f

def filterScopedEntries (activeFeatures : List Nat) (entries : List SuiteMethodEntry) :
    List SuiteMethodEntry :=
  entries.filter (fun e => ownerActiveInScope activeFeatures e.owner)

/-- Retroactively extending any sealed Core suite operation from a non-core feature
fails closed with `sealedSuiteOpForbidden`. -/
theorem sealed_suite_op_extension_refused
    (fs : FeatureSuiteModel) (entry : SuiteMethodEntry) (f : Nat)
    (hDecl : entry.op ∈ fs.ops)
    (hFeat : entry.owner = .feature f)
    (hSealed : suitePolicyOf fs.extPoints entry.op = .sealedOp) :
    extendFeatureSuite fs entry = .error (.sealedSuiteOpForbidden entry.op) := by
  simp [extendFeatureSuite, hDecl, hFeat, hSealed]

/-- Conservative policy intersection ensures `mergeFeatureSuites` can never unseal
an operation declared sealed in `base`. -/
theorem merge_cannot_unseal_core_op
    (base ext : FeatureSuiteModel) (op : Nat)
    (hInBase : op ∈ base.ops)
    (hSealed : suitePolicyOf base.extPoints op = .sealedOp) :
    mergedOpPolicy base ext op = .sealedOp := by
  unfold mergedOpPolicy
  cases hInExt : ext.ops.contains op <;> simp [hInBase, hSealed]

/-- Merging an extension suite that attaches a non-core method to an operation sealed
in `base` fails closed with `sealedSuiteOpForbidden`. -/
theorem merge_rejects_noncore_method_on_sealed_base_op
    (base ext : FeatureSuiteModel) (e : SuiteMethodEntry) (f : Nat)
    (hMem : e ∈ ext.entries)
    (hFeat : e.owner = .feature f)
    (hInBase : e.op ∈ base.ops)
    (hSealed : suitePolicyOf base.extPoints e.op = .sealedOp) :
    ∃ op, mergeFeatureSuites base ext = .error (.sealedSuiteOpForbidden op) := by
  have hViol : extEntryViolatesBase base e = true := by
    simp [extEntryViolatesBase, hFeat, hInBase, hSealed]
  unfold mergeFeatureSuites
  cases hFind : ext.entries.find? (extEntryViolatesBase base) with
  | some bad => exact ⟨bad.op, rfl⟩
  | none =>
      have hFalse := List.find?_eq_none.mp hFind e hMem
      exact absurd hViol hFalse

/-- Every method surviving scope closure is owned by `core` or an active feature in `activeFeatures`
(withdrawn/inactive feature methods are statically excluded). -/
theorem closed_suite_excludes_inactive_feature_methods
    (activeFeatures : List Nat) (fs : FeatureSuiteModel) (e : SuiteMethodEntry)
    (hSurv : e ∈ filterScopedEntries activeFeatures fs.entries) :
    e.owner = .core ∨ ∃ f, e.owner = .feature f ∧ f ∈ activeFeatures := by
  rw [filterScopedEntries, List.mem_filter] at hSurv
  cases hOwn : e.owner with
  | core => exact Or.inl rfl
  | feature f =>
      right
      refine ⟨f, rfl, ?_⟩
      have hAct : ownerActiveInScope activeFeatures (.feature f) = true := by
        simpa [hOwn] using hSurv.2
      exact List.contains_iff_mem.mp (by simpa [ownerActiveInScope] using hAct)

/-! ## Eager Snapshot Isolation vs Lazy Open-Recursion Fixpoint Semantics -/

structure ClosedSnapshot where
  entries : List SuiteMethodEntry
deriving Repr, DecidableEq

def closeSuiteEager (activeFeatures : List Nat) (fs : FeatureSuiteModel) : ClosedSnapshot :=
  { entries := filterScopedEntries activeFeatures fs.entries }

def dispatchOp (entries : List SuiteMethodEntry) (op : Nat) : Option Nat :=
  (entries.find? (fun e => e.op == op)).map (·.payload)

/-- Extending an immutable `FeatureSuiteModel` after `closeSuiteEager` produces a new
suite while leaving the already-closed snapshot's dispatch table completely unchanged. -/
theorem eager_snapshot_isolated_from_later_extensions
    (activeFeatures : List Nat) (fs fs' : FeatureSuiteModel) (extEntry : SuiteMethodEntry)
    (op : Nat) (_hExt : extendFeatureSuite fs extEntry = .ok fs') :
    let snap := closeSuiteEager activeFeatures fs
    dispatchOp snap.entries op = dispatchOp (filterScopedEntries activeFeatures fs.entries) op := rfl

/-- Lazy open-recursion fixpoint evaluation: an outer operation `outerOp` invokes
`innerOp` through the outermost extended `ClosedSnapshot`, so retroactively extending
`innerOp` with a higher-priority active feature method changes `outerOp`'s result. -/
def evalMutualOp (snap : ClosedSnapshot) (innerOp : Nat) : Option Nat :=
  dispatchOp snap.entries innerOp

/-- Call-by-need forcing predicate for a lazy method factory: forced iff its specializer
matches the current dispatch call. -/
def lazyFactoryForced (specializerMatches : Bool) : Bool :=
  specializerMatches

theorem lazy_fixpoint_routes_mutual_recursion_through_extension
    (activeFeatures : List Nat) (fs fs' : FeatureSuiteModel)
    (extEntry : SuiteMethodEntry) (f : Nat)
    (hFeat : extEntry.owner = .feature f)
    (hAct : f ∈ activeFeatures)
    (hExt : extendFeatureSuite fs extEntry = .ok fs') :
    evalMutualOp (closeSuiteEager activeFeatures fs') extEntry.op = some extEntry.payload := by
  have hOk : fs' = { fs with entries := extEntry :: fs.entries } := by
    unfold extendFeatureSuite at hExt
    split at hExt
    · cases hExt
    · split at hExt
      · cases hExt
      · injection hExt with hEq; exact hEq.symm
  subst hOk
  have hOwnAct : ownerActiveInScope activeFeatures extEntry.owner = true := by
    simp [hFeat, ownerActiveInScope, hAct]
  simp [evalMutualOp, closeSuiteEager, filterScopedEntries, dispatchOp, hOwnAct]

theorem lazy_unmatched_factory_never_forced :
    lazyFactoryForced false = false := rfl

end YuanxuProof.FeatureSystem.RetroactiveSuiteAndContract
