-- SPDX-FileCopyrightText: 2026 tao3k team and Contributors
--
-- SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

/-! Formal model and verification of Yuanxu's toggleable Feature sub-module
selection resolver (`module-system/feature/resolver.ss`).

Key invariants proved (with zero `sorryAx` and zero `native_decide`):
- Withdrawal Dominance (`withdrawal_dominates_implies`): an explicit `-flag`
  can never be re-activated by transitive `implies:` edges.
- Declared-Origin Closure (`active_subset_declared`): resolution never
  introduces an undeclared feature identifier.
- Requirement, Implication & Conflict Safety (`ready_requires_active_and_ordered`,
  `ready_implied_active_ordered`, `ready_conflict_free`,
  `withdrawn_hard_requirement_refused`): any `ready` plan satisfies all hard
  requirements, respects causal topological order, and is conflict-free.
- Constructive Separation (`naive_implies_without_fence_violates_withdrawal`):
  an unguarded `implies:` closure without a withdrawal fence violates `-flag`
  withdrawal safety, proving why the fence is strictly required. -/

namespace YuanxuProof.FeatureSystem.Resolution

/-- Concrete feature sub-module declaration inside a Core module's cold manifest. -/
structure FeatureDecl where
  id : Nat
  requires : List Nat
  implies : List Nat
  conflicts : List Nat
deriving Repr, DecidableEq

/-- Structured resolution diagnostics matching `module-system/feature/interface.ss`. -/
inductive ResolutionDiagnostic where
  | unknownFeature (feature : Nat)
  | contradictorySelection (feature : Nat)
  | withdrawnRequirement (fromFeature : Nat) (required : Nat)
  | missingDependency (fromFeature : Nat) (required : Nat)
  | featureConflict (fromFeature : Nat) (conflicting : Nat)
  | duplicateOrderEntry (feature : Nat)
  | orderMismatch (feature : Nat)
  | dependencyOrderViolation (prerequisite : Nat) (dependent : Nat)
deriving Repr, DecidableEq

inductive ResolutionStatus where
  | ready
  | rejected
deriving Repr, DecidableEq

structure FeaturePlan where
  status : ResolutionStatus
  active : List Nat
  withdrawn : List Nat
  ordered : List Nat
  diagnostics : List ResolutionDiagnostic
deriving Repr, DecidableEq

def declaredIds (declared : List FeatureDecl) : List Nat :=
  declared.map (·.id)

/-- Decidable first-occurrence index in a list. -/
def indexOfAux : List Nat → Nat → Nat → Option Nat
  | [], _, _ => none
  | x :: xs, target, idx =>
      if x == target then some idx else indexOfAux xs target (idx + 1)

def indexOf? (xs : List Nat) (target : Nat) : Option Nat :=
  indexOfAux xs target 0

/-- Concrete topological precedence checker: `a` strictly precedes `b` in `order`. -/
def precedesBool (order : List Nat) (a b : Nat) : Bool :=
  match indexOf? order a, indexOf? order b with
  | some i, some j => decide (i < j)
  | _, _ => false

/-- Propositional specification of strict topological precedence. -/
def Precedes (order : List Nat) (a b : Nat) : Prop :=
  ∃ i j, indexOf? order a = some i ∧ indexOf? order b = some j ∧ i < j

theorem precedesBool_eq_true_iff (order : List Nat) (a b : Nat) :
    precedesBool order a b = true ↔ Precedes order a b := by
  unfold precedesBool Precedes
  cases hi : indexOf? order a with
  | none =>
      simp
  | some i =>
      cases hj : indexOf? order b with
      | none =>
          simp
      | some j =>
          simp

/-- One step of withdrawal-fenced `implies:` expansion.
Only declared, non-withdrawn, not-yet-active implied targets are admitted. -/
def impliesStep (declared : List FeatureDecl) (withdrawn active : List Nat) : List Nat :=
  let validIds := declaredIds declared
  let additions :=
    declared.flatMap fun d =>
      if d.id ∈ active then
        d.implies.filter fun y =>
          decide (y ∈ validIds) && decide (y ∉ withdrawn) && decide (y ∉ active)
      else
        []
  active ++ additions

/-- Bounded fixed-point iteration of withdrawal-fenced `implies:` expansion. -/
def impliesClosure (declared : List FeatureDecl) (withdrawn : List Nat) :
    Nat → List Nat → List Nat
  | 0, active => active
  | fuel + 1, active => impliesClosure declared withdrawn fuel (impliesStep declared withdrawn active)

theorem impliesStep_preserves_not_withdrawn (declared : List FeatureDecl)
    (withdrawn active : List Nat)
    (hActive : ∀ f ∈ withdrawn, f ∉ active) :
    ∀ f ∈ withdrawn, f ∉ impliesStep declared withdrawn active := by
  intro f hf hmem
  unfold impliesStep at hmem
  rcases List.mem_append.mp hmem with hOld | hNew
  · exact hActive f hf hOld
  · obtain ⟨d, _, hInD⟩ := List.mem_flatMap.mp hNew
    by_cases hd : d.id ∈ active
    · simp only [hd, ↓reduceIte, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hInD
      exact hInD.2.1.2 hf
    · simp [hd] at hInD

theorem impliesClosure_disjoint_withdrawn (declared : List FeatureDecl)
    (withdrawn : List Nat) (fuel : Nat) (active : List Nat)
    (hActive : ∀ f ∈ withdrawn, f ∉ active) :
    ∀ f ∈ withdrawn, f ∉ impliesClosure declared withdrawn fuel active := by
  induction fuel generalizing active with
  | zero => exact hActive
  | succ n ih =>
      exact ih (impliesStep declared withdrawn active)
        (impliesStep_preserves_not_withdrawn declared withdrawn active hActive)

theorem impliesStep_subset_declared (declared : List FeatureDecl)
    (withdrawn active : List Nat)
    (hSub : ∀ x ∈ active, x ∈ declaredIds declared) :
    ∀ x ∈ impliesStep declared withdrawn active, x ∈ declaredIds declared := by
  intro x hx
  unfold impliesStep at hx
  rcases List.mem_append.mp hx with hOld | hNew
  · exact hSub x hOld
  · obtain ⟨d, _, hInD⟩ := List.mem_flatMap.mp hNew
    by_cases hd : d.id ∈ active
    · simp only [hd, ↓reduceIte, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hInD
      exact hInD.2.1.1
    · simp [hd] at hInD

theorem impliesClosure_subset_declared (declared : List FeatureDecl)
    (withdrawn : List Nat) (fuel : Nat) (active : List Nat)
    (hSub : ∀ x ∈ active, x ∈ declaredIds declared) :
    ∀ x ∈ impliesClosure declared withdrawn fuel active, x ∈ declaredIds declared := by
  induction fuel generalizing active with
  | zero => exact hSub
  | succ n ih =>
      exact ih (impliesStep declared withdrawn active)
        (impliesStep_subset_declared declared withdrawn active hSub)

theorem impliesClosure_monotone (declared : List FeatureDecl)
    (withdrawn : List Nat) (fuel : Nat) (active : List Nat) :
    ∀ x ∈ active, x ∈ impliesClosure declared withdrawn fuel active := by
  induction fuel generalizing active with
  | zero => intro x hx; exact hx
  | succ n ih =>
      intro x hx
      apply ih (impliesStep declared withdrawn active)
      unfold impliesStep
      exact List.mem_append_left _ hx

/-- Admission checks: all explicit `+flag`/`-flag` selections must be declared and disjoint. -/
def admissionDiagnostics (declared : List FeatureDecl) (enabled withdrawn : List Nat) :
    List ResolutionDiagnostic :=
  let validIds := declaredIds declared
  let unknownEnabled :=
    (enabled.filter fun f => decide (f ∉ validIds)).map ResolutionDiagnostic.unknownFeature
  let unknownWithdrawn :=
    (withdrawn.filter fun f => decide (f ∉ validIds)).map ResolutionDiagnostic.unknownFeature
  let contradictory :=
    (enabled.filter fun f => decide (f ∈ withdrawn)).map ResolutionDiagnostic.contradictorySelection
  unknownEnabled ++ unknownWithdrawn ++ contradictory

/-- Hard requirement checks for every active declared feature. -/
def requirementDiagnostics (declared : List FeatureDecl) (withdrawn active : List Nat) :
    List ResolutionDiagnostic :=
  declared.flatMap fun d =>
    if d.id ∈ active then
      d.requires.filterMap fun r =>
        if r ∈ withdrawn then some (ResolutionDiagnostic.withdrawnRequirement d.id r)
        else if r ∈ active then none
        else some (ResolutionDiagnostic.missingDependency d.id r)
    else
      []

/-- Conflict checks across all active declared features. -/
def conflictDiagnostics (declared : List FeatureDecl) (active : List Nat) :
    List ResolutionDiagnostic :=
  declared.flatMap fun d =>
    if d.id ∈ active then
      d.conflicts.filterMap fun c =>
        if c ∈ active then some (ResolutionDiagnostic.featureConflict d.id c)
        else none
    else
      []

/-- Decidable duplicate detector for proposed schedules. -/
def duplicateDiagnostics : List Nat → List ResolutionDiagnostic
  | [] => []
  | x :: xs =>
      (if x ∈ xs then [ResolutionDiagnostic.duplicateOrderEntry x] else []) ++
        duplicateDiagnostics xs

/-- Order validation checking set equality and topological precedence over
`requires ∪ (implies ∩ active)`. -/
def orderDiagnostics (declared : List FeatureDecl) (active order : List Nat) :
    List ResolutionDiagnostic :=
  let dups := duplicateDiagnostics order
  let missingFromOrder :=
    (active.filter fun f => decide (f ∉ order)).map ResolutionDiagnostic.orderMismatch
  let extraInOrder :=
    (order.filter fun f => decide (f ∉ active)).map ResolutionDiagnostic.orderMismatch
  let reqEdges :=
    declared.flatMap fun d =>
      if d.id ∈ active then
        d.requires.filterMap fun r =>
          if precedesBool order r d.id then none
          else some (ResolutionDiagnostic.dependencyOrderViolation r d.id)
      else
        []
  let impEdges :=
    declared.flatMap fun d =>
      if d.id ∈ active then
        d.implies.filterMap fun y =>
          if y ∈ active then
            if precedesBool order y d.id then none
            else some (ResolutionDiagnostic.dependencyOrderViolation y d.id)
          else
            none
      else
        []
  dups ++ missingFromOrder ++ extraInOrder ++ reqEdges ++ impEdges

/-- Seed active set: declared explicit `+flag` entries that are not withdrawn. -/
def initialActive (declared : List FeatureDecl) (enabled withdrawn : List Nat) : List Nat :=
  let validIds := declaredIds declared
  enabled.filter fun f => decide (f ∈ validIds) && decide (f ∉ withdrawn)

/-- Full pure specification of Yuanxu's feature selection resolver. -/
def resolve (declared : List FeatureDecl) (enabled withdrawn proposedOrder : List Nat)
    (fuel : Nat) : FeaturePlan :=
  let seed := initialActive declared enabled withdrawn
  let active := impliesClosure declared withdrawn fuel seed
  let diags :=
    admissionDiagnostics declared enabled withdrawn ++
    requirementDiagnostics declared withdrawn active ++
    conflictDiagnostics declared active ++
    orderDiagnostics declared active proposedOrder
  let status := if diags.isEmpty then ResolutionStatus.ready else ResolutionStatus.rejected
  { status := status
    active := active
    withdrawn := withdrawn
    ordered := if status == ResolutionStatus.ready then proposedOrder else []
    diagnostics := diags }

/-- Withdrawal dominance (`#inv-withdrawal-wins`): an explicit `-flag` can never
appear in the resolved active set, regardless of `implies:` chains. -/
theorem withdrawal_dominates_implies (declared : List FeatureDecl)
    (enabled withdrawn proposedOrder : List Nat) (fuel : Nat)
    (f : Nat) (hf : f ∈ withdrawn) :
    f ∉ (resolve declared enabled withdrawn proposedOrder fuel).active := by
  unfold resolve
  dsimp only
  apply impliesClosure_disjoint_withdrawn declared withdrawn fuel
    (initialActive declared enabled withdrawn)
  · intro w hw hMem
    unfold initialActive at hMem
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hMem
    exact hMem.2.2 hw
  · exact hf

/-- Declared-origin closure: resolved active features are strictly declared in Core. -/
theorem active_subset_declared (declared : List FeatureDecl)
    (enabled withdrawn proposedOrder : List Nat) (fuel : Nat)
    (f : Nat) (hf : f ∈ (resolve declared enabled withdrawn proposedOrder fuel).active) :
    f ∈ declaredIds declared := by
  unfold resolve at hf
  dsimp only at hf
  apply impliesClosure_subset_declared declared withdrawn fuel
    (initialActive declared enabled withdrawn)
  · intro x hx
    unfold initialActive at hx
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hx
    exact hx.2.1
  · exact hf

private theorem resolve_ready_diags_nil (declared : List FeatureDecl)
    (enabled withdrawn proposedOrder : List Nat) (fuel : Nat)
    (hReady : (resolve declared enabled withdrawn proposedOrder fuel).status = .ready) :
    (resolve declared enabled withdrawn proposedOrder fuel).diagnostics = [] := by
  unfold resolve at hReady ⊢
  dsimp only at hReady ⊢
  generalize (admissionDiagnostics declared enabled withdrawn ++
      requirementDiagnostics declared withdrawn
        (impliesClosure declared withdrawn fuel (initialActive declared enabled withdrawn)) ++
      conflictDiagnostics declared
        (impliesClosure declared withdrawn fuel (initialActive declared enabled withdrawn)) ++
      orderDiagnostics declared
        (impliesClosure declared withdrawn fuel (initialActive declared enabled withdrawn))
        proposedOrder) = diags at hReady ⊢
  cases diags with
  | nil => rfl
  | cons _ _ => simp at hReady

private theorem resolve_ready_ordered_eq (declared : List FeatureDecl)
    (enabled withdrawn proposedOrder : List Nat) (fuel : Nat)
    (hReady : (resolve declared enabled withdrawn proposedOrder fuel).status = .ready) :
    (resolve declared enabled withdrawn proposedOrder fuel).ordered = proposedOrder := by
  have hNil := resolve_ready_diags_nil declared enabled withdrawn proposedOrder fuel hReady
  unfold resolve at hNil ⊢
  dsimp only at hNil ⊢
  rw [hNil]
  rfl

/-- Selection consistency: a `ready` plan never accepts contradictory `+flag` / `-flag` selections. -/
theorem ready_contradiction_free (declared : List FeatureDecl)
    (enabled withdrawn proposedOrder : List Nat) (fuel : Nat)
    (hReady : (resolve declared enabled withdrawn proposedOrder fuel).status = .ready)
    (f : Nat) (hEnabled : f ∈ enabled) :
    f ∉ withdrawn := by
  intro hWithdrawn
  have hNil := resolve_ready_diags_nil declared enabled withdrawn proposedOrder fuel hReady
  have hMem : ResolutionDiagnostic.contradictorySelection f ∈
      (resolve declared enabled withdrawn proposedOrder fuel).diagnostics := by
    unfold resolve
    dsimp only
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    unfold admissionDiagnostics
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hEnabled, by simp [hWithdrawn]⟩, rfl⟩
  rw [hNil] at hMem
  cases hMem

/-- Requirement & dependency ordering (`#inv-dep-conflict`):
in any `ready` plan, every active feature's `requires:` targets are active,
not withdrawn, and strictly precede the dependent in `plan.ordered`. -/
theorem ready_requires_active_and_ordered (declared : List FeatureDecl)
    (enabled withdrawn proposedOrder : List Nat) (fuel : Nat)
    (hReady : (resolve declared enabled withdrawn proposedOrder fuel).status = .ready)
    (d : FeatureDecl) (hd : d ∈ declared)
    (hActive : d.id ∈ (resolve declared enabled withdrawn proposedOrder fuel).active)
    (r : Nat) (hr : r ∈ d.requires) :
    r ∈ (resolve declared enabled withdrawn proposedOrder fuel).active ∧
    r ∉ withdrawn ∧
    Precedes (resolve declared enabled withdrawn proposedOrder fuel).ordered r d.id := by
  have hNil := resolve_ready_diags_nil declared enabled withdrawn proposedOrder fuel hReady
  let active := impliesClosure declared withdrawn fuel (initialActive declared enabled withdrawn)
  have hActiveEq : (resolve declared enabled withdrawn proposedOrder fuel).active = active := rfl
  have hOrdEq := resolve_ready_ordered_eq declared enabled withdrawn proposedOrder fuel hReady
  rw [hActiveEq] at hActive ⊢
  rw [hOrdEq]
  have hNotWithdrawn : r ∉ withdrawn := by
    intro hrW
    have hMem : ResolutionDiagnostic.withdrawnRequirement d.id r ∈
        (resolve declared enabled withdrawn proposedOrder fuel).diagnostics := by
      unfold resolve
      dsimp only
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨d, hd, ?_⟩
      simp only [show d.id ∈ impliesClosure declared withdrawn fuel
        (initialActive declared enabled withdrawn) from hActive, ↓reduceIte, List.mem_filterMap]
      exact ⟨r, hr, by simp [hrW]⟩
    rw [hNil] at hMem
    cases hMem
  have hReqActive : r ∈ active := by
    by_cases hAct : r ∈ active
    · exact hAct
    · exfalso
      have hMem : ResolutionDiagnostic.missingDependency d.id r ∈
          (resolve declared enabled withdrawn proposedOrder fuel).diagnostics := by
        unfold resolve
        dsimp only
        apply List.mem_append_left
        apply List.mem_append_left
        apply List.mem_append_right
        apply List.mem_flatMap.mpr
        refine ⟨d, hd, ?_⟩
        simp only [show d.id ∈ impliesClosure declared withdrawn fuel
          (initialActive declared enabled withdrawn) from hActive, ↓reduceIte, List.mem_filterMap]
        exact ⟨r, hr, by
          simp [hNotWithdrawn,
            show r ∉ impliesClosure declared withdrawn fuel
              (initialActive declared enabled withdrawn) from hAct]⟩
      rw [hNil] at hMem
      cases hMem
  have hPrec : Precedes proposedOrder r d.id := by
    apply (precedesBool_eq_true_iff proposedOrder r d.id).mp
    cases hP : precedesBool proposedOrder r d.id with
    | true => rfl
    | false =>
        exfalso
        have hMem : ResolutionDiagnostic.dependencyOrderViolation r d.id ∈
            (resolve declared enabled withdrawn proposedOrder fuel).diagnostics := by
          unfold resolve
          dsimp only
          apply List.mem_append_right
          unfold orderDiagnostics
          apply List.mem_append_left
          apply List.mem_append_right
          apply List.mem_flatMap.mpr
          refine ⟨d, hd, ?_⟩
          simp only [show d.id ∈ impliesClosure declared withdrawn fuel
            (initialActive declared enabled withdrawn) from hActive, ↓reduceIte, List.mem_filterMap]
          exact ⟨r, hr, by simp [hP]⟩
        rw [hNil] at hMem
        cases hMem
  exact ⟨hReqActive, hNotWithdrawn, hPrec⟩

/-- Implied dependency ordering (`#inv-dep-conflict`):
whenever an active feature implies `y` and `y` is active (not withdrawn),
`y` strictly precedes `d.id` in `plan.ordered`. -/
theorem ready_implied_active_ordered (declared : List FeatureDecl)
    (enabled withdrawn proposedOrder : List Nat) (fuel : Nat)
    (hReady : (resolve declared enabled withdrawn proposedOrder fuel).status = .ready)
    (d : FeatureDecl) (hd : d ∈ declared)
    (hActive : d.id ∈ (resolve declared enabled withdrawn proposedOrder fuel).active)
    (y : Nat) (hyImp : y ∈ d.implies)
    (hyAct : y ∈ (resolve declared enabled withdrawn proposedOrder fuel).active) :
    Precedes (resolve declared enabled withdrawn proposedOrder fuel).ordered y d.id := by
  have hNil := resolve_ready_diags_nil declared enabled withdrawn proposedOrder fuel hReady
  have hOrdEq := resolve_ready_ordered_eq declared enabled withdrawn proposedOrder fuel hReady
  rw [hOrdEq]
  apply (precedesBool_eq_true_iff proposedOrder y d.id).mp
  cases hP : precedesBool proposedOrder y d.id with
  | true => rfl
  | false =>
      exfalso
      have hMem : ResolutionDiagnostic.dependencyOrderViolation y d.id ∈
          (resolve declared enabled withdrawn proposedOrder fuel).diagnostics := by
        unfold resolve
        dsimp only
        apply List.mem_append_right
        unfold orderDiagnostics
        apply List.mem_append_right
        apply List.mem_flatMap.mpr
        refine ⟨d, hd, ?_⟩
        simp only [show d.id ∈ impliesClosure declared withdrawn fuel
          (initialActive declared enabled withdrawn) from hActive, ↓reduceIte, List.mem_filterMap]
        exact ⟨y, hyImp, by
          simp [show y ∈ impliesClosure declared withdrawn fuel
            (initialActive declared enabled withdrawn) from hyAct, hP]⟩
      rw [hNil] at hMem
      cases hMem

/-- Conflict freedom (`#inv-dep-conflict`):
no two active features in a `ready` plan conflict. -/
theorem ready_conflict_free (declared : List FeatureDecl)
    (enabled withdrawn proposedOrder : List Nat) (fuel : Nat)
    (hReady : (resolve declared enabled withdrawn proposedOrder fuel).status = .ready)
    (d : FeatureDecl) (hd : d ∈ declared)
    (hActive : d.id ∈ (resolve declared enabled withdrawn proposedOrder fuel).active)
    (c : Nat) (hc : c ∈ d.conflicts) :
    c ∉ (resolve declared enabled withdrawn proposedOrder fuel).active := by
  intro hcAct
  have hNil := resolve_ready_diags_nil declared enabled withdrawn proposedOrder fuel hReady
  have hMem : ResolutionDiagnostic.featureConflict d.id c ∈
      (resolve declared enabled withdrawn proposedOrder fuel).diagnostics := by
    unfold resolve
    dsimp only
    apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨d, hd, ?_⟩
    simp only [show d.id ∈ impliesClosure declared withdrawn fuel
      (initialActive declared enabled withdrawn) from hActive, ↓reduceIte, List.mem_filterMap]
    exact ⟨c, hc, by
      simp [show c ∈ impliesClosure declared withdrawn fuel
        (initialActive declared enabled withdrawn) from hcAct]⟩
  rw [hNil] at hMem
  cases hMem

/-- Hard-requirement refusal: withdrawing a hard-required dependency always rejects the plan. -/
theorem withdrawn_hard_requirement_refused (declared : List FeatureDecl)
    (enabled withdrawn proposedOrder : List Nat) (fuel : Nat)
    (d : FeatureDecl) (hd : d ∈ declared)
    (hActive : d.id ∈ (resolve declared enabled withdrawn proposedOrder fuel).active)
    (r : Nat) (hr : r ∈ d.requires) (hrW : r ∈ withdrawn) :
    (resolve declared enabled withdrawn proposedOrder fuel).status = .rejected := by
  cases hStatus : (resolve declared enabled withdrawn proposedOrder fuel).status with
  | rejected => rfl
  | ready =>
      have hRes := ready_requires_active_and_ordered declared enabled withdrawn proposedOrder
        fuel hStatus d hd hActive r hr
      exact False.elim (hRes.2.1 hrW)

/-- Naive unguarded `implies:` expansion (omitting the `-flag` withdrawal fence). -/
def naiveImpliesStep (declared : List FeatureDecl) (active : List Nat) : List Nat :=
  let validIds := declaredIds declared
  let additions :=
    declared.flatMap fun d =>
      if d.id ∈ active then
        d.implies.filter fun y => decide (y ∈ validIds) && decide (y ∉ active)
      else
        []
  active ++ additions

def naiveImpliesClosure (declared : List FeatureDecl) : Nat → List Nat → List Nat
  | 0, active => active
  | fuel + 1, active => naiveImpliesClosure declared fuel (naiveImpliesStep declared active)

/-- Constructive Separation Theorem: without a withdrawal fence inside `implies:`,
enabling `+1` (which implies `2`) alongside `-2` re-activates the withdrawn feature `2`,
whereas Yuanxu's withdrawal-fenced `resolve` keeps `2` absent and produces a `ready` plan. -/
theorem naive_implies_without_fence_violates_withdrawal :
    let d1 : FeatureDecl := { id := 1, requires := [], implies := [2], conflicts := [] }
    let d2 : FeatureDecl := { id := 2, requires := [], implies := [], conflicts := [] }
    let declared := [d1, d2]
    let enabled := [1]
    let withdrawn := [2]
    (2 ∈ naiveImpliesClosure declared 1 enabled) ∧
    (2 ∉ (resolve declared enabled withdrawn [1] 1).active) ∧
    ((resolve declared enabled withdrawn [1] 1).status = .ready) := by
  decide

end YuanxuProof.FeatureSystem.Resolution
