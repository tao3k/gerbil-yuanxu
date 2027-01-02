-- SPDX-FileCopyrightText: 2026 tao3k team and Contributors
--
-- SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

import YuanxuProof.FeatureSystem.RetroactiveSuiteAndContract

/-! Formal verification of Inspectable, Rewritable, & Multi-Stage Feature
Effective Plans aligned with `gerbil-poo` (`:clan/poo/mop/methods/plan`):
- `module-system/feature/plan.ss` (`new-core-feature-operation-plan`,
  `extend-feature-operation-plan`, `lower-feature-operation-plan`,
  `feature-flag-guard-plan`, `optimize-feature-plan`, `instrument-feature-plan`)

Key invariants proved (zero `sorryAx`, zero `native_decide`, zero `partial`):
- `sealed_feature_plan_extension_refused`: extending a sealed Core operation plan
  from a non-core feature fails closed (`sealedFeaturePlanForbidden`).
- `core_feature_plan_always_admitted`: Core contributions are always admitted
  regardless of `extension-policy`.
- `scope_filter_excludes_inactive_contributions`: every contribution surviving
  scope lowering belongs either to `core` or to an active feature in `scope`.
- `scope_filter_retains_all_core_contributions`: every `core` contribution
  survives scope lowering.
- `planOptimize_preserves_eval`: algebraic plan optimization (dead empty chain
  and bracket elision, nested bracket fusion, constant-guard folding, pure
  constant sequence elision, zero-offset and constant map folding) preserves
  exact trace and return-value evaluation semantics for every plan.
- `feature_flag_guard_active_folds_to_then`: static feature-flag guards for an
  active feature fold completely to the optimized `then` branch.
- `feature_flag_guard_inactive_folds_to_else`: static feature-flag guards for an
  inactive/withdrawn feature fold completely to the optimized `else` branch.
- `feature_flag_guard_folded_eliminates_guard`: static folding eliminates the
  outer guard node when both branches are guard-free.
- `instrument_preserves_return_value` & `instrument_brackets_trace`: phase
  instrumentation wraps the execution trace with enter/exit markers while
  leaving the return value untouched.
- `unconstrained_sealed_bypass_counterexample`: omitting the default-closed
  extension-policy check permits unauthorized non-core writes to sealed plans. -/

namespace YuanxuProof.FeatureSystem.EffectivePlanSoundness

open YuanxuProof.FeatureSystem.SealedScopeBridge

/-! ## Default-Closed Core Feature Operation Plan Admission -/

inductive PlanExtensionPolicy where
  | sealed
  | openPolicy
deriving Repr, DecidableEq

inductive PlanQualifier where
  | around
  | before
  | primary
  | after
deriving Repr, DecidableEq

structure PlanContribution where
  owner : ProtocolOwner
  qualifier : PlanQualifier
  tag : Nat
  delta : Nat
deriving Repr, DecidableEq

structure FeatureOpPlanModel where
  op : Nat
  policy : PlanExtensionPolicy
  entries : List PlanContribution
deriving Repr, DecidableEq

inductive FeaturePlanError where
  | sealedFeaturePlanForbidden (op : Nat) (owner : ProtocolOwner)
deriving Repr, DecidableEq

def extendOpPlan (fop : FeatureOpPlanModel) (contrib : PlanContribution) :
    Except FeaturePlanError FeatureOpPlanModel :=
  match contrib.owner, fop.policy with
  | .core, _ => .ok { fop with entries := contrib :: fop.entries }
  | .feature _, .openPolicy => .ok { fop with entries := contrib :: fop.entries }
  | .feature fid, .sealed => .error (.sealedFeaturePlanForbidden fop.op (.feature fid))

def ownerActive (active : List Nat) : ProtocolOwner → Bool
  | .core => true
  | .feature fid => active.contains fid

def filterActiveContribs (active : List Nat) (entries : List PlanContribution) :
    List PlanContribution :=
  entries.filter (fun c => ownerActive active c.owner)

theorem sealed_feature_plan_extension_refused
    (fop : FeatureOpPlanModel) (fid : Nat) (q : PlanQualifier) (t d : Nat)
    (hSealed : fop.policy = .sealed) :
    extendOpPlan fop { owner := .feature fid, qualifier := q, tag := t, delta := d } =
      .error (.sealedFeaturePlanForbidden fop.op (.feature fid)) := by
  simp [extendOpPlan, hSealed]

theorem core_feature_plan_always_admitted
    (fop : FeatureOpPlanModel) (q : PlanQualifier) (t d : Nat) :
    extendOpPlan fop { owner := .core, qualifier := q, tag := t, delta := d } =
      .ok { fop with entries := { owner := .core, qualifier := q, tag := t, delta := d } :: fop.entries } := by
  simp [extendOpPlan]

theorem scope_filter_excludes_inactive_contributions
    (active : List Nat) (entries : List PlanContribution) (c : PlanContribution)
    (hMem : c ∈ filterActiveContribs active entries) :
    c.owner = .core ∨ ∃ fid, c.owner = .feature fid ∧ fid ∈ active := by
  simp only [filterActiveContribs, List.mem_filter] at hMem
  cases hOwn : c.owner with
  | core => exact Or.inl rfl
  | feature fid =>
    simp [ownerActive, hOwn] at hMem
    exact Or.inr ⟨fid, rfl, hMem.2⟩

theorem scope_filter_retains_all_core_contributions
    (active : List Nat) (entries : List PlanContribution) (c : PlanContribution)
    (hIn : c ∈ entries) (hCore : c.owner = .core) :
    c ∈ filterActiveContribs active entries := by
  simp [filterActiveContribs, ownerActive, hCore, hIn]

/-! ## Algebraic EffectivePlan AST, Semantics, Partial Evaluation & Instrumentation -/

inductive FeatureEffectivePlan where
  | pureConst (val : Nat)
  | callStep (tag : Nat) (delta : Nat)
  | seq2 (first : FeatureEffectivePlan) (second : FeatureEffectivePlan)
  | bracket (before : List Nat) (core : FeatureEffectivePlan) (after : List Nat)
  | chain (label : Nat) (methods : List Nat) (fallback : FeatureEffectivePlan)
  | guardConst (flag : Nat) (decision : Option Bool)
      (thenPlan : FeatureEffectivePlan) (elsePlan : FeatureEffectivePlan)
  | mapConst (offset : Nat) (inner : FeatureEffectivePlan)
  | err (code : Nat)
deriving Repr, DecidableEq

def evalChain (methods : List Nat) (fbTrace : List Nat) (fbVal : Option Nat) :
    List Nat × Option Nat :=
  (methods ++ fbTrace, fbVal)

def evalPlan (env : Nat → Bool) (input : Nat) : FeatureEffectivePlan → List Nat × Option Nat
  | .pureConst v => ([], some v)
  | .callStep tag delta => ([tag], some (input + delta))
  | .seq2 p1 p2 =>
    let r1 := evalPlan env input p1
    let r2 := evalPlan env input p2
    (r1.1 ++ r2.1, r2.2)
  | .bracket b c a =>
    let rc := evalPlan env input c
    (b ++ rc.1 ++ a, rc.2)
  | .chain _ ms fb =>
    let rfb := evalPlan env input fb
    evalChain ms rfb.1 rfb.2
  | .guardConst flag _ t e =>
    if env flag then evalPlan env input t else evalPlan env input e
  | .mapConst offset inner =>
    let ri := evalPlan env input inner
    (ri.1, ri.2.map (· + offset))
  | .err _ => ([], none)

def GuardsConsistent (env : Nat → Bool) : FeatureEffectivePlan → Prop
  | .pureConst _ => True
  | .callStep _ _ => True
  | .seq2 p1 p2 => GuardsConsistent env p1 ∧ GuardsConsistent env p2
  | .bracket _ c _ => GuardsConsistent env c
  | .chain _ _ fb => GuardsConsistent env fb
  | .guardConst flag dec t e =>
    (∀ b, dec = some b → env flag = b) ∧ GuardsConsistent env t ∧ GuardsConsistent env e
  | .mapConst _ inner => GuardsConsistent env inner
  | .err _ => True

def planHasGuards : FeatureEffectivePlan → Bool
  | .pureConst _ => false
  | .callStep _ _ => false
  | .seq2 p1 p2 => planHasGuards p1 || planHasGuards p2
  | .bracket _ c _ => planHasGuards c
  | .chain _ _ fb => planHasGuards fb
  | .guardConst _ _ _ _ => true
  | .mapConst _ inner => planHasGuards inner
  | .err _ => false

/-! ### Modular Algebraic Optimization Steps -/

def optSeq2 (o1 o2 : FeatureEffectivePlan) : FeatureEffectivePlan :=
  match o1 with
  | .pureConst _ => o2
  | _ => .seq2 o1 o2

def optBracket (b : List Nat) (oc : FeatureEffectivePlan) (a : List Nat) : FeatureEffectivePlan :=
  match oc with
  | .bracket b2 inner a2 =>
    match b ++ b2, a2 ++ a with
    | [], [] => inner
    | mb, ma => .bracket mb inner ma
  | other =>
    match b, a with
    | [], [] => other
    | _, _ => .bracket b other a

def optChain (lbl : Nat) (ms : List Nat) (ofb : FeatureEffectivePlan) : FeatureEffectivePlan :=
  match ms with
  | [] => ofb
  | _ => .chain lbl ms ofb

def optMapConst (offset : Nat) (oi : FeatureEffectivePlan) : FeatureEffectivePlan :=
  match offset with
  | 0 => oi
  | _ =>
    match oi with
    | .pureConst v => .pureConst (v + offset)
    | other => .mapConst offset other

def planOptimize : FeatureEffectivePlan → FeatureEffectivePlan
  | .pureConst v => .pureConst v
  | .callStep t d => .callStep t d
  | .seq2 p1 p2 => optSeq2 (planOptimize p1) (planOptimize p2)
  | .bracket b c a => optBracket b (planOptimize c) a
  | .chain lbl ms fb => optChain lbl ms (planOptimize fb)
  | .guardConst flag dec t e =>
    match dec with
    | some true => planOptimize t
    | some false => planOptimize e
    | none => .guardConst flag none (planOptimize t) (planOptimize e)
  | .mapConst offset inner => optMapConst offset (planOptimize inner)
  | .err code => .err code

private theorem evalPlan_optSeq2 (env : Nat → Bool) (input : Nat)
    (o1 o2 : FeatureEffectivePlan) :
    evalPlan env input (optSeq2 o1 o2) = evalPlan env input (.seq2 o1 o2) := by
  cases o1 <;> rfl

private theorem evalPlan_optBracket (env : Nat → Bool) (input : Nat)
    (b : List Nat) (oc : FeatureEffectivePlan) (a : List Nat) :
    evalPlan env input (optBracket b oc a) = evalPlan env input (.bracket b oc a) := by
  cases oc with
  | bracket b2 inner a2 =>
    dsimp only [optBracket]
    have hEq :
        evalPlan env input (.bracket (b ++ b2) inner (a2 ++ a)) =
          evalPlan env input (.bracket b (.bracket b2 inner a2) a) := by
      simp [evalPlan, List.append_assoc]
    cases hb : b ++ b2 <;> cases ha : a2 ++ a
    · rw [← hEq, hb, ha]; simp [evalPlan]
    · rw [← hEq, hb, ha]
    · rw [← hEq, hb, ha]
    · rw [← hEq, hb, ha]
  | pureConst _ | callStep _ _ | seq2 _ _ | chain _ _ _
  | guardConst _ _ _ _ | mapConst _ _ | err _ =>
    dsimp only [optBracket]
    cases b <;> cases a <;> simp [evalPlan]

private theorem evalPlan_optChain (env : Nat → Bool) (input : Nat)
    (lbl : Nat) (ms : List Nat) (ofb : FeatureEffectivePlan) :
    evalPlan env input (optChain lbl ms ofb) = evalPlan env input (.chain lbl ms ofb) := by
  cases ms <;> rfl

private theorem evalPlan_optMapConst (env : Nat → Bool) (input : Nat)
    (offset : Nat) (oi : FeatureEffectivePlan) :
    evalPlan env input (optMapConst offset oi) = evalPlan env input (.mapConst offset oi) := by
  cases offset with
  | zero =>
    unfold optMapConst
    simp only [evalPlan]
    cases h : evalPlan env input oi with
    | mk tr val =>
      cases val <;> simp
  | succ k =>
    unfold optMapConst
    cases oi <;> rfl

theorem planOptimize_preserves_eval
    (env : Nat → Bool) (input : Nat) (p : FeatureEffectivePlan)
    (hGuards : GuardsConsistent env p) :
    evalPlan env input (planOptimize p) = evalPlan env input p := by
  induction p with
  | pureConst _ | callStep _ _ | err _ => rfl
  | seq2 p1 p2 ih1 ih2 =>
    obtain ⟨hg1, hg2⟩ := hGuards
    rw [planOptimize, evalPlan_optSeq2]
    show (let r1 := evalPlan env input (planOptimize p1)
          let r2 := evalPlan env input (planOptimize p2)
          (r1.1 ++ r2.1, r2.2)) = _
    rw [ih1 hg1, ih2 hg2]; rfl
  | bracket b c a ih =>
    rw [planOptimize, evalPlan_optBracket]
    show (let rc := evalPlan env input (planOptimize c)
          (b ++ rc.1 ++ a, rc.2)) = _
    rw [ih hGuards]; rfl
  | chain lbl ms fb ih =>
    rw [planOptimize, evalPlan_optChain]
    show (let rfb := evalPlan env input (planOptimize fb)
          evalChain ms rfb.1 rfb.2) = _
    rw [ih hGuards]; rfl
  | guardConst flag dec t e iht ihe =>
    obtain ⟨hDec, hgt, hge⟩ := hGuards
    cases dec with
    | none =>
      show (if env flag then evalPlan env input (planOptimize t)
            else evalPlan env input (planOptimize e)) = _
      rw [iht hgt, ihe hge]; rfl
    | some b =>
      have hEnv : env flag = b := hDec b rfl
      cases b
      · rw [planOptimize]
        show evalPlan env input (planOptimize e) =
          if env flag then evalPlan env input t else evalPlan env input e
        rw [hEnv, ihe hge]; rfl
      · rw [planOptimize]
        show evalPlan env input (planOptimize t) =
          if env flag then evalPlan env input t else evalPlan env input e
        rw [hEnv, iht hgt]; rfl
  | mapConst offset inner ih =>
    rw [planOptimize, evalPlan_optMapConst]
    show (let ri := evalPlan env input (planOptimize inner)
          (ri.1, ri.2.map (· + offset))) = _
    rw [ih hGuards]; rfl

/-! ## Static Profile-Time Feature-Flag Guard Specialization -/

def lowerFeatureFlagGuard (active : List Nat) (flag : Nat)
    (thenPlan elsePlan : FeatureEffectivePlan) : FeatureEffectivePlan :=
  .guardConst flag (some (active.contains flag)) thenPlan elsePlan

theorem feature_flag_guard_active_folds_to_then
    (active : List Nat) (flag : Nat) (thenPlan elsePlan : FeatureEffectivePlan)
    (hActive : flag ∈ active) :
    planOptimize (lowerFeatureFlagGuard active flag thenPlan elsePlan) =
      planOptimize thenPlan := by
  have hCont : active.contains flag = true := List.contains_iff_mem.mpr hActive
  unfold lowerFeatureFlagGuard
  rw [hCont]
  rfl

theorem feature_flag_guard_inactive_folds_to_else
    (active : List Nat) (flag : Nat) (thenPlan elsePlan : FeatureEffectivePlan)
    (hInactive : flag ∉ active) :
    planOptimize (lowerFeatureFlagGuard active flag thenPlan elsePlan) =
      planOptimize elsePlan := by
  have hCont : active.contains flag = false := by
    cases h : active.contains flag with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp h) hInactive
  unfold lowerFeatureFlagGuard
  rw [hCont]
  rfl

private theorem hasGuards_optSeq2 (o1 o2 : FeatureEffectivePlan)
    (h1 : planHasGuards o1 = false) (h2 : planHasGuards o2 = false) :
    planHasGuards (optSeq2 o1 o2) = false := by
  cases o1 with
  | pureConst _ => exact h2
  | _ => show (planHasGuards _ || planHasGuards o2) = false; rw [h1, h2]; rfl

private theorem hasGuards_optBracket (b : List Nat) (oc : FeatureEffectivePlan) (a : List Nat)
    (hc : planHasGuards oc = false) :
    planHasGuards (optBracket b oc a) = false := by
  cases oc with
  | bracket b2 inner a2 =>
    dsimp only [optBracket]
    cases b ++ b2 <;> cases a2 ++ a <;> exact hc
  | pureConst _ | callStep _ _ | seq2 _ _ | chain _ _ _
  | guardConst _ _ _ _ | mapConst _ _ | err _ =>
    dsimp only [optBracket]
    cases b <;> cases a <;> exact hc

private theorem hasGuards_optChain (lbl : Nat) (ms : List Nat) (ofb : FeatureEffectivePlan)
    (hfb : planHasGuards ofb = false) :
    planHasGuards (optChain lbl ms ofb) = false := by
  cases ms <;> exact hfb

private theorem hasGuards_optMapConst (offset : Nat) (oi : FeatureEffectivePlan)
    (hi : planHasGuards oi = false) :
    planHasGuards (optMapConst offset oi) = false := by
  cases offset with
  | zero => exact hi
  | succ _ =>
    unfold optMapConst
    cases oi with
    | pureConst _ => rfl
    | _ => exact hi

theorem planOptimize_preserves_guardFree
    (p : FeatureEffectivePlan) (hNoGuards : planHasGuards p = false) :
    planHasGuards (planOptimize p) = false := by
  induction p with
  | pureConst _ | callStep _ _ | err _ => rfl
  | seq2 p1 p2 ih1 ih2 =>
    simp only [planHasGuards, Bool.or_eq_false_iff] at hNoGuards
    exact hasGuards_optSeq2 _ _ (ih1 hNoGuards.1) (ih2 hNoGuards.2)
  | bracket b c a ih =>
    exact hasGuards_optBracket b _ a (ih hNoGuards)
  | chain lbl ms fb ih =>
    exact hasGuards_optChain lbl ms _ (ih hNoGuards)
  | guardConst _ _ _ _ =>
    simp [planHasGuards] at hNoGuards
  | mapConst offset inner ih =>
    exact hasGuards_optMapConst offset _ (ih hNoGuards)

theorem feature_flag_guard_folded_eliminates_guard
    (active : List Nat) (flag : Nat) (thenPlan elsePlan : FeatureEffectivePlan)
    (ht : planHasGuards thenPlan = false) (he : planHasGuards elsePlan = false) :
    planHasGuards (planOptimize (lowerFeatureFlagGuard active flag thenPlan elsePlan)) = false := by
  by_cases hIn : flag ∈ active
  · rw [feature_flag_guard_active_folds_to_then active flag thenPlan elsePlan hIn]
    exact planOptimize_preserves_guardFree thenPlan ht
  · rw [feature_flag_guard_inactive_folds_to_else active flag thenPlan elsePlan hIn]
    exact planOptimize_preserves_guardFree elsePlan he

/-! ## Non-Intrusive Phase Instrumentation -/

def instrumentPlan (enterTag exitTag : Nat) (p : FeatureEffectivePlan) : FeatureEffectivePlan :=
  .bracket [enterTag] p [exitTag]

theorem instrument_preserves_return_value
    (env : Nat → Bool) (input enterTag exitTag : Nat) (p : FeatureEffectivePlan) :
    (evalPlan env input (instrumentPlan enterTag exitTag p)).2 =
      (evalPlan env input p).2 := by
  rfl

theorem instrument_brackets_trace
    (env : Nat → Bool) (input enterTag exitTag : Nat) (p : FeatureEffectivePlan) :
    (evalPlan env input (instrumentPlan enterTag exitTag p)).1 =
      [enterTag] ++ (evalPlan env input p).1 ++ [exitTag] := by
  rfl

/-! ## Negative Control: Unconstrained Bypass Violates Sealed Core Plan -/

def unconstrainedExtendOpPlan (fop : FeatureOpPlanModel) (contrib : PlanContribution) :
    FeatureOpPlanModel :=
  { fop with entries := contrib :: fop.entries }

theorem unconstrained_sealed_bypass_counterexample :
    ∃ (fop : FeatureOpPlanModel) (c : PlanContribution),
      fop.policy = .sealed ∧
      c.owner = .feature 7 ∧
      c ∈ (unconstrainedExtendOpPlan fop c).entries ∧
      extendOpPlan fop c = .error (.sealedFeaturePlanForbidden fop.op (.feature 7)) := by
  refine ⟨{ op := 1, policy := .sealed, entries := [] },
          { owner := .feature 7, qualifier := .around, tag := 99, delta := 1 },
          rfl, rfl, by simp [unconstrainedExtendOpPlan], rfl⟩

end YuanxuProof.FeatureSystem.EffectivePlanSoundness
