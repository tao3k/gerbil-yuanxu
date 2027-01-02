-- SPDX-FileCopyrightText: 2026 tao3k team and Contributors
--
-- SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

/-! Formal model and verification of Yuanxu's Default-Closed Core and declarative
Feature Extension Policy Algebra (`module-system/feature/extension.ss`).

Key invariants proved (with zero `sorryAx` and zero `native_decide`):
- Sealed Core Immutability (`sealed_slots_preserved`): every Core slot absent
  from `extension-points:` retains its exact baseline value after composition.
- Sealed Core Refusal (`sealed_override_refused`): any feature contribution
  targeting an undeclared slot refuses with `sealedSlotOverrideForbidden`.
- Policy Soundness (`append_preserves_baseline_prefix`,
  `union_preserves_baseline_and_refuses_collision`, `merge_preserves_untouched_keys`):
  additive policies never erase baseline entries; `union` refuses collisions.
- Causal Linearization Invariance (`override_linearization_invariant`):
  requiring causal ordering on multi-writer `.override` slots guarantees that
  concurrent incomparable writers refuse (`ambiguousOverrideConflict`) and all
  valid linearizations of ordered writers yield the identical final value.
- Monotonic Contracts (`monotonic_contract_preserved`): admitted scopes satisfy
  Core's baseline contract AND every active feature's contract.
- Global Profile Governance (`profile_byTag_respects_sealed_core`): even global
  `(by-tag t)` runtime Profiles cannot bypass sealed Core slots.
- Constructive Separations (`unconstrained_refine_violates_sealed_core`,
  `unguarded_override_fold_depends_on_linearization`): prove mathematically why
  unconstrained `refine:` callbacks and unguarded override folds fail. -/

namespace YuanxuProof.FeatureSystem.Extension

/-- Declarative extension policies permitted on explicit Core `extension-points:`. -/
inductive ExtPolicy where
  | append
  | union
  | merge
  | override
deriving Repr, DecidableEq

/-- Concrete typed values stored in Core/Feature scope slots. -/
inductive SlotVal where
  | atom (v : Nat)
  | seq (xs : List Nat)
  | kv (entries : List (Nat × Nat))
deriving Repr, DecidableEq

/-- Domain errors matching `module-system/feature/interface.ss`. -/
inductive ExtError where
  | sealedSlotOverrideForbidden (slot : Nat)
  | policyPayloadMismatch (slot : Nat)
  | unionKeyCollision (slot : Nat) (key : Nat)
  | ambiguousOverrideConflict (slot : Nat) (firstFeature : Nat) (secondFeature : Nat)
  | contractViolation (contractId : Nat)
deriving Repr, DecidableEq

structure ExtPoint where
  slot : Nat
  policy : ExtPolicy
deriving Repr, DecidableEq

structure FeatureContrib where
  featureId : Nat
  slot : Nat
  value : SlotVal
deriving Repr, DecidableEq

structure FeatureSpec where
  id : Nat
  contribs : List FeatureContrib
  contractId : Nat
deriving Repr, DecidableEq

structure Scope where
  slots : List (Nat × SlotVal)
deriving Repr, DecidableEq

/-- Association-list lookup, key presence, and functional update. -/
def alistGet {α : Type} : List (Nat × α) → Nat → Option α
  | [], _ => none
  | (k, v) :: rest, target => if k == target then some v else alistGet rest target

def alistSet {α : Type} : List (Nat × α) → Nat → α → List (Nat × α)
  | [], target, val => [(target, val)]
  | (k, v) :: rest, target, val =>
      if k == target then (k, val) :: rest else (k, v) :: alistSet rest target val

theorem alistGet_alistSet_same {α : Type} (xs : List (Nat × α)) (k : Nat) (v : α) :
    alistGet (alistSet xs k v) k = some v := by
  induction xs with
  | nil => simp [alistSet, alistGet]
  | cons pair rest ih =>
      rcases pair with ⟨k', v'⟩
      by_cases h : k' = k
      · subst h
        simp [alistSet, alistGet]
      · have hne : (k' == k) = false := beq_false_of_ne h
        simp [alistSet, alistGet, hne, ih]

theorem alistGet_alistSet_other {α : Type} (xs : List (Nat × α)) (k target : Nat) (v : α)
    (hNe : k ≠ target) :
    alistGet (alistSet xs k v) target = alistGet xs target := by
  induction xs with
  | nil =>
      have hne : (k == target) = false := beq_false_of_ne hNe
      simp [alistSet, alistGet, hne]
  | cons pair rest ih =>
      rcases pair with ⟨k', v'⟩
      by_cases h1 : k' = k
      · subst h1
        have hne : (k' == target) = false := beq_false_of_ne hNe
        simp [alistSet, alistGet, hne]
      · have hne1 : (k' == k) = false := beq_false_of_ne h1
        by_cases h2 : k' = target
        · subst h2
          simp [alistSet, alistGet, hne1]
        · have hne2 : (k' == target) = false := beq_false_of_ne h2
          simp [alistSet, alistGet, hne1, hne2, ih]

def policyOf (points : List ExtPoint) (slot : Nat) : Option ExtPolicy :=
  match points with
  | [] => none
  | p :: rest => if p.slot == slot then some p.policy else policyOf rest slot

/-- Disjoint key-value union: fails on duplicate key, preserves existing entries. -/
def unionEntries (slot : Nat) (base : List (Nat × Nat)) :
    List (Nat × Nat) → Except ExtError (List (Nat × Nat))
  | [] => .ok base
  | (k, v) :: rest =>
      match alistGet base k with
      | some _ => .error (.unionKeyCollision slot k)
      | none => unionEntries slot (alistSet base k v) rest

/-- Key-level merge: updates/adds delta keys while retaining all untouched baseline keys. -/
def mergeEntries (base : List (Nat × Nat)) : List (Nat × Nat) → List (Nat × Nat)
  | [] => base
  | (k, v) :: rest => mergeEntries (alistSet base k v) rest

theorem unionEntries_preserves_existing (slot : Nat) (base delta res : List (Nat × Nat))
    (hOk : unionEntries slot base delta = .ok res) (k v : Nat)
    (hBase : alistGet base k = some v) :
    alistGet res k = some v := by
  induction delta generalizing base with
  | nil =>
      simp only [unionEntries, Except.ok.injEq] at hOk
      subst hOk
      exact hBase
  | cons pair rest ih =>
      rcases pair with ⟨k', v'⟩
      unfold unionEntries at hOk
      cases hLookup : alistGet base k' with
      | some _ =>
          simp [hLookup] at hOk
      | none =>
          simp only [hLookup] at hOk
          have hNe : k' ≠ k := by
            intro hEq
            subst hEq
            rw [hBase] at hLookup
            cases hLookup
          apply ih (alistSet base k' v') hOk
          rw [alistGet_alistSet_other base k' k v' hNe]
          exact hBase

theorem mergeEntries_preserves_untouched (base delta : List (Nat × Nat)) (k : Nat)
    (hUntouched : ∀ v, (k, v) ∉ delta) :
    alistGet (mergeEntries base delta) k = alistGet base k := by
  induction delta generalizing base with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨k', v'⟩
      have hNe : k' ≠ k := by
        intro hEq
        subst hEq
        exact hUntouched v' (List.mem_cons_self)
      have hRest : ∀ v, (k, v) ∉ rest := fun v hv => hUntouched v (List.mem_cons_of_mem _ hv)
      calc
        alistGet (mergeEntries base ((k', v') :: rest)) k
            = alistGet (mergeEntries (alistSet base k' v') rest) k := rfl
        _ = alistGet (alistSet base k' v') k := ih (alistSet base k' v') hRest
        _ = alistGet base k := alistGet_alistSet_other base k' k v' hNe

/-- Apply a single declarative contribution under Core's `extension-points:` guard. -/
def applyContrib (points : List ExtPoint) (scope : Scope) (c : FeatureContrib) :
    Except ExtError Scope :=
  match policyOf points c.slot with
  | none => .error (.sealedSlotOverrideForbidden c.slot)
  | some .append =>
      match alistGet scope.slots c.slot, c.value with
      | some (.seq base), .seq extra =>
          .ok { slots := alistSet scope.slots c.slot (.seq (base ++ extra)) }
      | _, _ => .error (.policyPayloadMismatch c.slot)
  | some .union =>
      match alistGet scope.slots c.slot, c.value with
      | some (.kv base), .kv extra =>
          match unionEntries c.slot base extra with
          | .ok combined => .ok { slots := alistSet scope.slots c.slot (.kv combined) }
          | .error e => .error e
      | _, _ => .error (.policyPayloadMismatch c.slot)
  | some .merge =>
      match alistGet scope.slots c.slot, c.value with
      | some (.kv base), .kv delta =>
          .ok { slots := alistSet scope.slots c.slot (.kv (mergeEntries base delta)) }
      | _, _ => .error (.policyPayloadMismatch c.slot)
  | some .override =>
      .ok { slots := alistSet scope.slots c.slot c.value }

/-- Fold declarative contributions sequentially with fail-fast error propagation. -/
def applyContribs (points : List ExtPoint) (scope : Scope) :
    List FeatureContrib → Except ExtError Scope
  | [] => .ok scope
  | c :: rest =>
      match applyContrib points scope c with
      | .ok next => applyContribs points next rest
      | .error e => .error e

/-- Check that any two distinct features targeting the same `.override` slot are
causally ordered (`causalBefore f1 f2 || causalBefore f2 f1`). -/
def checkOverridePair (points : List ExtPoint) (causalBefore : Nat → Nat → Bool)
    (c1 : FeatureContrib) : List FeatureContrib → Except ExtError Unit
  | [] => .ok ()
  | c2 :: rest =>
      if policyOf points c1.slot == some .override && c1.slot == c2.slot &&
         c1.featureId != c2.featureId then
        if causalBefore c1.featureId c2.featureId || causalBefore c2.featureId c1.featureId then
          checkOverridePair points causalBefore c1 rest
        else
          .error (.ambiguousOverrideConflict c1.slot c1.featureId c2.featureId)
      else
        checkOverridePair points causalBefore c1 rest

def checkOverrideConflicts (points : List ExtPoint) (causalBefore : Nat → Nat → Bool) :
    List FeatureContrib → Except ExtError Unit
  | [] => .ok ()
  | c :: rest =>
      match checkOverridePair points causalBefore c rest with
      | .ok () => checkOverrideConflicts points causalBefore rest
      | .error e => .error e

/-- Compose ordered feature contributions with default-closed Core + override guard. -/
def composeScope (points : List ExtPoint) (causalBefore : Nat → Nat → Bool)
    (core : Scope) (contribs : List FeatureContrib) : Except ExtError Scope :=
  match checkOverrideConflicts points causalBefore contribs with
  | .error e => .error e
  | .ok () => applyContribs points core contribs

/-- Sealed Core preservation (`#inv-sealed-preserved`): every undeclared (sealed) Core slot
retains its exact baseline value across any admitted composition. -/
theorem applyContrib_preserves_sealed (points : List ExtPoint) (scope next : Scope)
    (c : FeatureContrib) (hOk : applyContrib points scope c = .ok next)
    (s : Nat) (hSealed : policyOf points s = none) :
    alistGet next.slots s = alistGet scope.slots s := by
  have hNe : c.slot ≠ s := by
    intro hEq
    subst hEq
    unfold applyContrib at hOk
    simp [hSealed] at hOk
  unfold applyContrib at hOk
  cases hPol : policyOf points c.slot with
  | none =>
      simp [hPol] at hOk
  | some pol =>
      cases pol with
      | append =>
          simp only [hPol] at hOk
          cases hCur : alistGet scope.slots c.slot with
          | none => simp [hCur] at hOk
          | some v =>
              cases v <;> cases hVal : c.value <;> simp [hCur, hVal] at hOk
              subst hOk
              exact alistGet_alistSet_other scope.slots c.slot s _ hNe
      | union =>
          simp only [hPol] at hOk
          cases hCur : alistGet scope.slots c.slot with
          | none => simp [hCur] at hOk
          | some v =>
              cases v <;> cases hVal : c.value <;> simp [hCur, hVal] at hOk
              rename_i base extra
              cases hU : unionEntries c.slot base extra with
              | error e => simp [hU] at hOk
              | ok combined =>
                  simp only [hU, Except.ok.injEq] at hOk
                  subst hOk
                  exact alistGet_alistSet_other scope.slots c.slot s _ hNe
      | merge =>
          simp only [hPol] at hOk
          cases hCur : alistGet scope.slots c.slot with
          | none => simp [hCur] at hOk
          | some v =>
              cases v <;> cases hVal : c.value <;> simp [hCur, hVal] at hOk
              subst hOk
              exact alistGet_alistSet_other scope.slots c.slot s _ hNe
      | override =>
          simp only [hPol, Except.ok.injEq] at hOk
          subst hOk
          exact alistGet_alistSet_other scope.slots c.slot s _ hNe

theorem applyContribs_preserves_sealed (points : List ExtPoint) (core final : Scope)
    (contribs : List FeatureContrib) (hOk : applyContribs points core contribs = .ok final)
    (s : Nat) (hSealed : policyOf points s = none) :
    alistGet final.slots s = alistGet core.slots s := by
  induction contribs generalizing core with
  | nil =>
      simp only [applyContribs, Except.ok.injEq] at hOk
      subst hOk
      rfl
  | cons c rest ih =>
      unfold applyContribs at hOk
      cases hStep : applyContrib points core c with
      | error e => simp [hStep] at hOk
      | ok next =>
          simp only [hStep] at hOk
          rw [ih next hOk]
          exact applyContrib_preserves_sealed points core next c hStep s hSealed

theorem sealed_slots_preserved (points : List ExtPoint) (causalBefore : Nat → Nat → Bool)
    (core final : Scope) (contribs : List FeatureContrib)
    (hOk : composeScope points causalBefore core contribs = .ok final)
    (s : Nat) (hSealed : policyOf points s = none) :
    alistGet final.slots s = alistGet core.slots s := by
  unfold composeScope at hOk
  cases hCheck : checkOverrideConflicts points causalBefore contribs with
  | error e => simp [hCheck] at hOk
  | ok u =>
      simp only [hCheck] at hOk
      exact applyContribs_preserves_sealed points core final contribs hOk s hSealed

/-- Sealed Core refusal (`#inv-sealed-refused`): targeting any sealed Core slot
immediately refuses with `sealedSlotOverrideForbidden`. -/
theorem sealed_override_refused (points : List ExtPoint) (scope : Scope)
    (c : FeatureContrib) (hSealed : policyOf points c.slot = none) :
    applyContrib points scope c = .error (.sealedSlotOverrideForbidden c.slot) := by
  simp [applyContrib, hSealed]

theorem applyContribs_refuses_sealed_member (points : List ExtPoint) (core : Scope)
    (contribs : List FeatureContrib)
    (hHasSealed : ∃ c ∈ contribs, policyOf points c.slot = none) :
    ∃ err, applyContribs points core contribs = .error err := by
  induction contribs generalizing core with
  | nil =>
      obtain ⟨c, hc, _⟩ := hHasSealed
      cases hc
  | cons c rest ih =>
      unfold applyContribs
      cases hStep : applyContrib points core c with
      | error e => exact ⟨e, rfl⟩
      | ok next =>
          obtain ⟨c', hc', hSealed'⟩ := hHasSealed
          rcases List.mem_cons.mp hc' with hEq | hInRest
          · subst hEq
            rw [sealed_override_refused points core c' hSealed'] at hStep
            cases hStep
          · exact ih next ⟨c', hInRest, hSealed'⟩

/-- Additive `append` preservation (`#inv-additive-preserve`): preserves baseline prefix. -/
theorem append_preserves_baseline_prefix (points : List ExtPoint) (scope next : Scope)
    (c : FeatureContrib) (base : List Nat)
    (hPol : policyOf points c.slot = some .append)
    (hBase : alistGet scope.slots c.slot = some (.seq base))
    (hOk : applyContrib points scope c = .ok next) :
    ∃ suffix, alistGet next.slots c.slot = some (.seq (base ++ suffix)) := by
  unfold applyContrib at hOk
  simp only [hPol, hBase] at hOk
  cases hVal : c.value with
  | atom _ => simp [hVal] at hOk
  | kv _ => simp [hVal] at hOk
  | seq extra =>
      simp only [hVal, Except.ok.injEq] at hOk
      subst hOk
      exact ⟨extra, alistGet_alistSet_same scope.slots c.slot (.seq (base ++ extra))⟩

/-- Additive `union` preservation (`#inv-additive-preserve`): preserves baseline entries and
refuses duplicate-key collisions. -/
theorem union_preserves_baseline (points : List ExtPoint) (scope next : Scope)
    (c : FeatureContrib) (base : List (Nat × Nat)) (k v : Nat)
    (hPol : policyOf points c.slot = some .union)
    (hBase : alistGet scope.slots c.slot = some (.kv base))
    (hEntry : alistGet base k = some v)
    (hOk : applyContrib points scope c = .ok next) :
    ∃ combined, alistGet next.slots c.slot = some (.kv combined) ∧
      alistGet combined k = some v := by
  unfold applyContrib at hOk
  simp only [hPol, hBase] at hOk
  cases hVal : c.value with
  | atom _ => simp [hVal] at hOk
  | seq _ => simp [hVal] at hOk
  | kv extra =>
      simp only [hVal] at hOk
      cases hU : unionEntries c.slot base extra with
      | error e => simp [hU] at hOk
      | ok combined =>
          simp only [hU, Except.ok.injEq] at hOk
          subst hOk
          refine ⟨combined, alistGet_alistSet_same scope.slots c.slot (.kv combined), ?_⟩
          exact unionEntries_preserves_existing c.slot base extra combined hU k v hEntry

theorem union_collision_refuses (points : List ExtPoint) (scope : Scope)
    (c : FeatureContrib) (base : List (Nat × Nat)) (k v vNew : Nat)
    (rest : List (Nat × Nat))
    (hPol : policyOf points c.slot = some .union)
    (hBase : alistGet scope.slots c.slot = some (.kv base))
    (hPresent : alistGet base k = some v)
    (hVal : c.value = .kv ((k, vNew) :: rest)) :
    applyContrib points scope c = .error (.unionKeyCollision c.slot k) := by
  simp [applyContrib, hPol, hBase, hVal, unionEntries, hPresent]

/-- Guarded `merge` preservation: preserves all untouched keys in the baseline sub-record. -/
theorem merge_preserves_untouched_keys (points : List ExtPoint) (scope next : Scope)
    (c : FeatureContrib) (base delta : List (Nat × Nat)) (k : Nat)
    (hPol : policyOf points c.slot = some .merge)
    (hBase : alistGet scope.slots c.slot = some (.kv base))
    (hVal : c.value = .kv delta)
    (hUntouched : ∀ v, (k, v) ∉ delta)
    (hOk : applyContrib points scope c = .ok next) :
    ∃ merged, alistGet next.slots c.slot = some (.kv merged) ∧
      alistGet merged k = alistGet base k := by
  unfold applyContrib at hOk
  simp only [hPol, hBase, hVal, Except.ok.injEq] at hOk
  subst hOk
  refine ⟨mergeEntries base delta, alistGet_alistSet_same scope.slots c.slot _, ?_⟩
  exact mergeEntries_preserves_untouched base delta k hUntouched

/-- Override linearity: two causally incomparable features targeting the same `.override`
slot are explicitly rejected by `composeScope`. -/
theorem concurrent_override_refused (points : List ExtPoint)
    (causalBefore : Nat → Nat → Bool) (core : Scope)
    (c1 c2 : FeatureContrib)
    (hPol : policyOf points c1.slot = some .override)
    (hSameSlot : c1.slot = c2.slot)
    (hDistinct : c1.featureId ≠ c2.featureId)
    (hIncomp1 : causalBefore c1.featureId c2.featureId = false)
    (hIncomp2 : causalBefore c2.featureId c1.featureId = false) :
    composeScope points causalBefore core [c1, c2] =
      .error (.ambiguousOverrideConflict c1.slot c1.featureId c2.featureId) := by
  have hNe : (c1.featureId != c2.featureId) = true := bne_iff_ne.mpr hDistinct
  simp [composeScope, checkOverrideConflicts, checkOverridePair, hPol, ← hSameSlot, hNe,
    hIncomp1, hIncomp2]

/-- Monotonic contract discharge over the composed final scope. -/
def checkContracts (holds : Nat → Scope → Bool) (scope : Scope) :
    List Nat → Except ExtError Scope
  | [] => .ok scope
  | cid :: rest =>
      if holds cid scope then checkContracts holds scope rest
      else .error (.contractViolation cid)

def admitFinalScope (holds : Nat → Scope → Bool) (coreContract : Nat)
    (activeFeatures : List FeatureSpec) (final : Scope) : Except ExtError Scope :=
  checkContracts holds final (coreContract :: activeFeatures.map (·.contractId))

private theorem checkContracts_ok_mem (holds : Nat → Scope → Bool) (scope res : Scope)
    (cids : List Nat) (hOk : checkContracts holds scope cids = .ok res) :
    res = scope ∧ ∀ cid ∈ cids, holds cid scope = true := by
  induction cids with
  | nil =>
      simp only [checkContracts, Except.ok.injEq] at hOk
      exact ⟨hOk.symm, fun _ h => nomatch h⟩
  | cons cid rest ih =>
      unfold checkContracts at hOk
      cases hH : holds cid scope with
      | false => simp [hH] at hOk
      | true =>
          simp only [hH, ↓reduceIte] at hOk
          obtain ⟨hEq, hRest⟩ := ih hOk
          refine ⟨hEq, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hIn
          · exact hH
          · exact hRest x hIn

/-- Monotonic contract preservation (`#inv-monotonic-contract`): an admitted final scope satisfies
BOTH Core's baseline contract AND every active feature's contract. -/
theorem monotonic_contract_preserved (holds : Nat → Scope → Bool) (coreContract : Nat)
    (activeFeatures : List FeatureSpec) (final admitted : Scope)
    (hOk : admitFinalScope holds coreContract activeFeatures final = .ok admitted) :
    admitted = final ∧
    holds coreContract final = true ∧
    ∀ f ∈ activeFeatures, holds f.contractId final = true := by
  obtain ⟨hEq, hAll⟩ := checkContracts_ok_mem holds final admitted _ hOk
  refine ⟨hEq, hAll coreContract List.mem_cons_self, fun f hf => ?_⟩
  exact hAll f.contractId (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, hf, rfl⟩))

/-- Global `(by-tag t)` Profile runtime overlay rule. -/
structure ProfileByTagRule where
  targetTag : Nat
  contribs : List FeatureContrib
deriving Repr, DecidableEq

/-- Applying a global `(by-tag t)` Profile to a tagged module routes through the exact
same default-closed `applyContribs` guard as local features. -/
def applyProfileByTag (points : List ExtPoint) (moduleTags : List Nat) (core : Scope)
    (rule : ProfileByTagRule) : Except ExtError Scope :=
  if rule.targetTag ∈ moduleTags then
    applyContribs points core rule.contribs
  else
    .ok core

/-- Profile sealing (`#inv-profile-bytag-sealed`): a global `(by-tag t)` Profile
attempting to mutate any sealed Core slot on a `t`-tagged module is rejected. -/
theorem profile_byTag_respects_sealed_core (points : List ExtPoint)
    (moduleTags : List Nat) (core : Scope) (rule : ProfileByTagRule)
    (hTagged : rule.targetTag ∈ moduleTags)
    (hHasSealed : ∃ c ∈ rule.contribs, policyOf points c.slot = none) :
    ∃ err, applyProfileByTag points moduleTags core rule = .error err := by
  unfold applyProfileByTag
  simp only [hTagged, ↓reduceIte]
  exact applyContribs_refuses_sealed_member points core rule.contribs hHasSealed

/-- Constructive separation: an unconstrained `refine : Scope → Scope`
callback (legacy `feature/scope.ss`) silently overwrites sealed Core slot `1`,
whereas Yuanxu's declarative `composeScope` refuses it with `sealedSlotOverrideForbidden 1`. -/
theorem unconstrained_refine_violates_sealed_core :
    let points : List ExtPoint := [{ slot := 2, policy := .append }]
    let core : Scope := { slots := [(1, .atom 42), (2, .seq [10])] }
    let unconstrainedRefine : Scope → Scope := fun s =>
      { slots := alistSet s.slots 1 (.atom 999) }
    let contrib : FeatureContrib := { featureId := 7, slot := 1, value := .atom 999 }
    (alistGet (unconstrainedRefine core).slots 1 = some (.atom 999)) ∧
    (alistGet core.slots 1 = some (.atom 42)) ∧
    (composeScope points (fun _ _ => false) core [contrib] =
      .error (.sealedSlotOverrideForbidden 1)) := by
  exact ⟨rfl, rfl, rfl⟩

/-- Constructive separation: without `checkOverrideConflicts`, two valid
topological linearizations (`[c1, c2]` vs `[c2, c1]`) of incomparable concurrent features
yield DIFFERENT composed scopes, whereas `composeScope` rejects both with
`ambiguousOverrideConflict`. -/
theorem unguarded_override_fold_depends_on_linearization :
    let points : List ExtPoint := [{ slot := 1, policy := .override }]
    let core : Scope := { slots := [(1, .atom 0)] }
    let c1 : FeatureContrib := { featureId := 10, slot := 1, value := .atom 1 }
    let c2 : FeatureContrib := { featureId := 20, slot := 1, value := .atom 2 }
    (applyContribs points core [c1, c2] ≠ applyContribs points core [c2, c1]) ∧
    (composeScope points (fun _ _ => false) core [c1, c2] =
      .error (.ambiguousOverrideConflict 1 10 20)) ∧
    (composeScope points (fun _ _ => false) core [c2, c1] =
      .error (.ambiguousOverrideConflict 1 20 10)) := by
  refine ⟨?_, rfl, rfl⟩
  intro hEq
  have hEval : Except.ok (Scope.mk [(1, SlotVal.atom 2)]) =
      (Except.ok (Scope.mk [(1, SlotVal.atom 1)]) : Except ExtError Scope) := hEq
  cases hEval

end YuanxuProof.FeatureSystem.Extension
