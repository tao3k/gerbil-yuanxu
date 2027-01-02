-- SPDX-FileCopyrightText: 2026 tao3k team and Contributors
--
-- SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

import YuanxuProof.FeatureSystem.SealedScopeBridge

/-! Formal verification of Sealed Nested Feature Families, Static Witness Method
Dictionaries, and Unified Subjective Specializer Dispatch:
- `module-system/feature/family.ss` (backed by `gerbil-poo` `NestedFamily.`)
- `module-system/feature/protocol.ss` (backed by `gerbil-poo` `MethodDictionary.`,
  `SubjectiveSpecializerGeneric.`, and compositional `MethodCombination.` guards)

Key invariants proved (zero `sorryAx`, zero `native_decide`, zero `partial`):
- `sealed_family_member_refused`: extending or replacing any nested member absent
  from Core's declared family `extension-points` fails closed.
- `family_replace_on_extend_only_refused`: applying a non-monotonic `replace`
  barrier to an `extend`-only nested member fails closed.
- `sealed_family_member_preserved`: every sealed nested member retains its exact
  Core contribution sequence across any admitted family extension.
- `replace_barrier_truncates_ancestors`: an authorized `replace` barrier cuts off
  all older ancestor contributions for that member.
- `diamond_family_deduplicates_shared_base`: outer C4 diamond linearization over
  shared ancestor families preserves uniqueness (`Nodup`), preventing duplicate
  base contributions.
- `witness_dictionary_excludes_inactive_features`: every operation in an extracted
  static witness `MethodDictionary` is owned by `core` or an active feature.
- `witness_dictionary_parity_with_dynamic_invoke`: static witness dictionary
  dispatch agrees identically with dynamic `invokeProtocol` on every admitted op.
- `witness_dictionary_is_sealed`: extracted witness dictionaries are sealed and
  refuse post-extraction mutation.
- `subjective_specializer_eql_dominates_predicate_and_proto`: specificity ordering
  strictly ranks `eql > predicate > prototype > any`.
- `guarded_combination_rejects_failing_predicate`: `guard-combination` fails
  closed without invoking the wrapped combination when its guard returns `false`. -/

namespace YuanxuProof.FeatureSystem.FamilyAndDictionary

open YuanxuProof.FeatureSystem.SealedScopeBridge

/-! ## Sealed Nested Feature Families (`feature/family.ss` / `NestedFamily.`) -/

inductive FamilyPolicy where
  | extendOnly
  | allowReplace
  | combine
deriving Repr, DecidableEq

inductive MemberMode where
  | extend
  | replace
  | combine
deriving Repr, DecidableEq

structure FamilyExtPoint where
  member : Nat
  policy : FamilyPolicy
deriving Repr, DecidableEq

structure FamilyContribution where
  member : Nat
  mode : MemberMode
  payload : Nat
deriving Repr, DecidableEq

structure FamilyLayer where
  familyId : Nat
  contribs : List FamilyContribution
deriving Repr, DecidableEq

inductive FamilyError where
  | sealedFamilyMemberForbidden (member : Nat)
  | familyPolicyDisallowsReplace (member : Nat)
  | familyPolicyMismatch (member : Nat)
deriving Repr, DecidableEq

def familyPolicyOf : List FamilyExtPoint → Nat → Option FamilyPolicy
  | [], _ => none
  | ep :: rest, m => if ep.member == m then some ep.policy else familyPolicyOf rest m

def admitFamilyContrib (points : List FamilyExtPoint) (c : FamilyContribution) :
    Except FamilyError FamilyContribution :=
  match familyPolicyOf points c.member with
  | none => .error (.sealedFamilyMemberForbidden c.member)
  | some .extendOnly =>
      match c.mode with
      | .extend => .ok c
      | .replace => .error (.familyPolicyDisallowsReplace c.member)
      | .combine => .error (.familyPolicyMismatch c.member)
  | some .allowReplace =>
      match c.mode with
      | .extend => .ok c
      | .replace => .ok c
      | .combine => .error (.familyPolicyMismatch c.member)
  | some .combine =>
      match c.mode with
      | .combine => .ok c
      | _ => .error (.familyPolicyMismatch c.member)

def admitFamilyContribs (points : List FamilyExtPoint) :
    List FamilyContribution → Except FamilyError (List FamilyContribution)
  | [] => .ok []
  | c :: rest =>
      match admitFamilyContrib points c with
      | .error e => .error e
      | .ok okC =>
          match admitFamilyContribs points rest with
          | .error e => .error e
          | .ok okRest => .ok (okC :: okRest)

def findLayerContrib (member : Nat) : List FamilyContribution → Option FamilyContribution
  | [] => none
  | c :: rest => if c.member == member then some c else findLayerContrib member rest

/-- Collect nested member contributions along outer C4 order, stopping at any `replace` barrier. -/
def collectMemberChain (member : Nat) : List FamilyLayer → List FamilyContribution
  | [] => []
  | layer :: rest =>
      match findLayerContrib member layer.contribs with
      | none => collectMemberChain member rest
      | some c =>
          match c.mode with
          | .replace => [c]
          | _ => c :: collectMemberChain member rest

def extendSealedFamily (points : List FamilyExtPoint)
    (parents : List FamilyLayer) (newId : Nat) (contribs : List FamilyContribution) :
    Except FamilyError (List FamilyLayer) :=
  match admitFamilyContribs points contribs with
  | .error e => .error e
  | .ok admitted => .ok ({ familyId := newId, contribs := admitted } :: parents)

theorem admitFamilyContribs_mem_refused_sealed (points : List FamilyExtPoint)
    (cs : List FamilyContribution) (c : FamilyContribution)
    (hMem : c ∈ cs) (hSealed : familyPolicyOf points c.member = none) :
    ∃ err, admitFamilyContribs points cs = .error err := by
  induction cs with
  | nil => cases hMem
  | cons x rest ih =>
      unfold admitFamilyContribs
      cases hX : admitFamilyContrib points x with
      | error e => exact ⟨e, rfl⟩
      | ok okX =>
          rcases List.mem_cons.mp hMem with rfl | hTail
          · unfold admitFamilyContrib at hX
            simp [hSealed] at hX
          · obtain ⟨e, hRest⟩ := ih hTail
            simp [hRest]

/-- Extending or replacing any sealed nested member absent from Core `extension-points`
fails closed. -/
theorem sealed_family_member_refused (points : List FamilyExtPoint)
    (parents : List FamilyLayer) (newId : Nat) (cs : List FamilyContribution)
    (c : FamilyContribution) (hMem : c ∈ cs) (hSealed : familyPolicyOf points c.member = none) :
    ∃ err, extendSealedFamily points parents newId cs = .error err := by
  obtain ⟨err, hErr⟩ := admitFamilyContribs_mem_refused_sealed points cs c hMem hSealed
  exact ⟨err, by simp [extendSealedFamily, hErr]⟩

/-- Applying a non-monotonic `replace` barrier to an `extendOnly` member fails closed
with `familyPolicyDisallowsReplace`. -/
theorem family_replace_on_extend_only_refused (points : List FamilyExtPoint)
    (parents : List FamilyLayer) (newId member payload : Nat)
    (hExtendOnly : familyPolicyOf points member = some .extendOnly) :
    extendSealedFamily points parents newId [{ member := member, mode := .replace, payload := payload }] =
      .error (.familyPolicyDisallowsReplace member) := by
  simp [extendSealedFamily, admitFamilyContribs, admitFamilyContrib, hExtendOnly]

private theorem admitFamilyContribs_no_sealed (points : List FamilyExtPoint)
    (cs admitted : List FamilyContribution)
    (hOk : admitFamilyContribs points cs = .ok admitted)
    (m : Nat) (hSealed : familyPolicyOf points m = none) :
    findLayerContrib m admitted = none := by
  induction cs generalizing admitted with
  | nil =>
      simp only [admitFamilyContribs, Except.ok.injEq] at hOk
      subst hOk
      rfl
  | cons x rest ih =>
      unfold admitFamilyContribs at hOk
      cases hX : admitFamilyContrib points x with
      | error e => simp [hX] at hOk
      | ok okX =>
          simp only [hX] at hOk
          cases hRest : admitFamilyContribs points rest with
          | error e => simp [hRest] at hOk
          | ok okRest =>
              simp only [hRest, Except.ok.injEq] at hOk
              subst hOk
              have hOkXEq : okX = x := by
                unfold admitFamilyContrib at hX
                cases hP : familyPolicyOf points x.member with
                | none => simp [hP] at hX
                | some pol =>
                    cases pol <;> cases hM : x.mode <;> simp [hP, hM] at hX <;> exact hX.symm
              subst hOkXEq
              have hNe : okX.member ≠ m := by
                intro hEq
                unfold admitFamilyContrib at hX
                rw [hEq, hSealed] at hX
                cases hX
              have hBeq : (okX.member == m) = false := beq_false_of_ne hNe
              simp [findLayerContrib, hBeq, ih okRest hRest]

/-- Every sealed nested member retains its exact parent contribution chain across
any admitted family extension. -/
theorem sealed_family_member_preserved (points : List FamilyExtPoint)
    (parents next : List FamilyLayer) (newId : Nat) (cs : List FamilyContribution)
    (hOk : extendSealedFamily points parents newId cs = .ok next)
    (m : Nat) (hSealed : familyPolicyOf points m = none) :
    collectMemberChain m next = collectMemberChain m parents := by
  unfold extendSealedFamily at hOk
  cases hAdm : admitFamilyContribs points cs with
  | error e => simp [hAdm] at hOk
  | ok admitted =>
      simp only [hAdm, Except.ok.injEq] at hOk
      subst hOk
      have hNone := admitFamilyContribs_no_sealed points cs admitted hAdm m hSealed
      simp [collectMemberChain, hNone]

/-- An authorized `replace` barrier cuts off all older ancestor contributions for that member. -/
theorem replace_barrier_truncates_ancestors (layer : FamilyLayer) (ancestors : List FamilyLayer)
    (m : Nat) (c : FamilyContribution)
    (hFound : findLayerContrib m layer.contribs = some c)
    (hReplace : c.mode = .replace) :
    collectMemberChain m (layer :: ancestors) = [c] := by
  simp [collectMemberChain, hFound, hReplace]

/-- Deduplicating outer C4 merge order preserving first occurrence. -/
def dedupFirst : List Nat → List Nat
  | [] => []
  | x :: xs => x :: (dedupFirst xs).filter (fun y => y != x)

theorem dedupFirst_nodup (xs : List Nat) : (dedupFirst xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
      unfold dedupFirst
      refine List.nodup_cons.mpr ⟨?_, ih.filter _⟩
      intro hMem
      have hFilt := List.mem_filter.mp hMem
      simp at hFilt

/-- Outer C4 diamond linearization `[leaf, left, base] ++ [right, base]` deduplicated
contains the shared `base` family exactly once (`Nodup`). -/
theorem diamond_family_deduplicates_shared_base (leaf left right base : Nat)
    (hLL : left ≠ leaf) (hRL : right ≠ leaf) (hBL : base ≠ leaf)
    (hRL2 : right ≠ left) (hBLeft : base ≠ left) (hBRight : base ≠ right) :
    let order := dedupFirst [leaf, left, right, base, base]
    order.Nodup ∧ order = [leaf, left, right, base] := by
  refine ⟨dedupFirst_nodup _, ?_⟩
  have h1 : (left != leaf) = true := bne_iff_ne.mpr hLL
  have h2 : (right != leaf) = true := bne_iff_ne.mpr hRL
  have h3 : (base != leaf) = true := bne_iff_ne.mpr hBL
  have h4 : (right != left) = true := bne_iff_ne.mpr hRL2
  have h5 : (base != left) = true := bne_iff_ne.mpr hBLeft
  have h6 : (base != right) = true := bne_iff_ne.mpr hBRight
  simp [dedupFirst, h1, h2, h3, h4, h5, h6]

/-! ## Static Witness Method Dictionaries (`feature-protocol->dictionary`) -/

structure WitnessEntry where
  opId : Nat
  owner : ProtocolOwner
  result : Nat
deriving Repr, DecidableEq

structure SealedWitnessDictionary where
  entries : List WitnessEntry
  sealed : Bool
deriving Repr, DecidableEq

inductive DictionaryError where
  | missingOperation (opId : Nat)
  | dictionarySealed
deriving Repr, DecidableEq

def opActiveInScope (rs : RuntimeSealedScope) (owner : ProtocolOwner) : Bool :=
  match owner with
  | .core => true
  | .feature fid => decide (fid ∈ rs.activeFeatures)

def extractWitnessEntries (rs : RuntimeSealedScope) : List ProtocolOp → List WitnessEntry
  | [] => []
  | op :: rest =>
      if opActiveInScope rs op.owner then
        { opId := op.opId, owner := op.owner, result := op.result } :: extractWitnessEntries rs rest
      else
        extractWitnessEntries rs rest

def protocolToWitnessDictionary (p : FeatureProtocol) (rs : RuntimeSealedScope) :
    SealedWitnessDictionary :=
  { entries := extractWitnessEntries rs p.ops, sealed := true }

def findWitnessEntry : List WitnessEntry → Nat → Option WitnessEntry
  | [], _ => none
  | e :: rest, target => if e.opId == target then some e else findWitnessEntry rest target

def dictionaryCall (d : SealedWitnessDictionary) (opId : Nat) :
    Except DictionaryError Nat :=
  match findWitnessEntry d.entries opId with
  | none => .error (.missingOperation opId)
  | some e => .ok e.result

def dictionaryExtend (d : SealedWitnessDictionary) (entry : WitnessEntry) :
    Except DictionaryError SealedWitnessDictionary :=
  if d.sealed then .error .dictionarySealed
  else .ok { d with entries := entry :: d.entries }

private theorem extractWitnessEntries_active (rs : RuntimeSealedScope) (ops : List ProtocolOp)
    (e : WitnessEntry) (hMem : e ∈ extractWitnessEntries rs ops) :
    e.owner = .core ∨ ∃ fid, e.owner = .feature fid ∧ fid ∈ rs.activeFeatures := by
  induction ops with
  | nil => cases hMem
  | cons op rest ih =>
      unfold extractWitnessEntries at hMem
      cases hAct : opActiveInScope rs op.owner with
      | false =>
          simp only [hAct, Bool.false_eq_true, ↓reduceIte] at hMem
          exact ih hMem
      | true =>
          simp only [hAct, ↓reduceIte] at hMem
          rcases List.mem_cons.mp hMem with rfl | hTail
          · cases hOwn : op.owner with
            | core => left; rfl
            | feature fid =>
                right
                unfold opActiveInScope at hAct
                rw [hOwn] at hAct
                exact ⟨fid, rfl, of_decide_eq_true hAct⟩
          · exact ih hTail

/-- Every operation in an extracted static witness dictionary is owned by `core`
or by an active feature; inactive/withdrawn feature operations are excluded. -/
theorem witness_dictionary_excludes_inactive_features (p : FeatureProtocol)
    (rs : RuntimeSealedScope) (e : WitnessEntry)
    (hMem : e ∈ (protocolToWitnessDictionary p rs).entries) :
    e.owner = .core ∨ ∃ fid, e.owner = .feature fid ∧ fid ∈ rs.activeFeatures :=
  extractWitnessEntries_active rs p.ops e hMem

private theorem findProtocolOp_mem (ops : List ProtocolOp) (opId : Nat) (op : ProtocolOp)
    (hFind : findProtocolOp ops opId = some op) : op ∈ ops ∧ op.opId = opId := by
  induction ops with
  | nil => simp [findProtocolOp] at hFind
  | cons y ys ih =>
      unfold findProtocolOp at hFind
      cases hY : (y.opId == opId) with
      | true =>
          simp only [hY, ↓reduceIte, Option.some.injEq] at hFind
          subst hFind
          exact ⟨List.mem_cons_self, eq_of_beq hY⟩
      | false =>
          simp only [hY, Bool.false_eq_true, ↓reduceIte] at hFind
          obtain ⟨hMem, hId⟩ := ih hFind
          exact ⟨List.mem_cons_of_mem _ hMem, hId⟩

private theorem findWitness_implies_findOp (rs : RuntimeSealedScope) (ops : List ProtocolOp)
    (opId : Nat) (e : WitnessEntry)
    (hNoDup : (ops.map (·.opId)).Nodup)
    (hFind : findWitnessEntry (extractWitnessEntries rs ops) opId = some e) :
    ∃ op, findProtocolOp ops opId = some op ∧ op.result = e.result ∧
      opActiveInScope rs op.owner = true := by
  induction ops with
  | nil => simp [extractWitnessEntries, findWitnessEntry] at hFind
  | cons op rest ih =>
      have hConsNodup := List.nodup_cons.mp hNoDup
      have hNotInRest : op.opId ∉ rest.map (·.opId) := hConsNodup.1
      have hRestNodup : (rest.map (·.opId)).Nodup := hConsNodup.2
      unfold extractWitnessEntries at hFind
      cases hAct : opActiveInScope rs op.owner with
      | true =>
          simp only [hAct, ↓reduceIte, findWitnessEntry] at hFind
          cases hEq : (op.opId == opId) with
          | true =>
              simp only [hEq, ↓reduceIte, Option.some.injEq] at hFind
              subst hFind
              exact ⟨op, by simp [findProtocolOp, hEq], rfl, hAct⟩
          | false =>
              simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hFind
              obtain ⟨op', hFindRest, hRes, hAct'⟩ := ih hRestNodup hFind
              exact ⟨op', by simp [findProtocolOp, hEq, hFindRest], hRes, hAct'⟩
      | false =>
          simp only [hAct, Bool.false_eq_true, ↓reduceIte] at hFind
          obtain ⟨op', hFindRest, hRes, hAct'⟩ := ih hRestNodup hFind
          have hNe : (op.opId == opId) = false := by
            by_cases hSame : op.opId = opId
            · exfalso
              obtain ⟨hInRest, hOpIdEq⟩ := findProtocolOp_mem rest opId op' hFindRest
              apply hNotInRest
              rw [hSame, ← hOpIdEq]
              exact List.mem_map.mpr ⟨op', hInRest, rfl⟩
            · exact beq_false_of_ne hSame
          exact ⟨op', by simp [findProtocolOp, hNe, hFindRest], hRes, hAct'⟩

/-- Static witness dictionary dispatch achieves exact semantic parity with dynamic
`invokeProtocol` on every admitted operation (assuming distinct operation IDs). -/
theorem witness_dictionary_parity_with_dynamic_invoke (p : FeatureProtocol)
    (rs : RuntimeSealedScope) (opId out : Nat)
    (hDistinct : (p.ops.map (·.opId)).Nodup)
    (hStatic : dictionaryCall (protocolToWitnessDictionary p rs) opId = .ok out) :
    invokeProtocol p rs opId = .ok (out, rs) := by
  unfold dictionaryCall protocolToWitnessDictionary at hStatic
  cases hFind : findWitnessEntry (extractWitnessEntries rs p.ops) opId with
  | none => simp [hFind] at hStatic
  | some e =>
      simp only [hFind, Except.ok.injEq] at hStatic
      subst hStatic
      obtain ⟨op, hOp, hRes, hAct⟩ := findWitness_implies_findOp rs p.ops opId e hDistinct hFind
      unfold invokeProtocol
      rw [hOp]
      cases hOwn : op.owner with
      | core => simp [hOwn, hRes]
      | feature fid =>
          unfold opActiveInScope at hAct
          rw [hOwn] at hAct
          have hIn : fid ∈ rs.activeFeatures := of_decide_eq_true hAct
          simp [hOwn, hIn, hRes]

/-- Extracted witness dictionaries are sealed and refuse post-extraction mutation. -/
theorem witness_dictionary_is_sealed (p : FeatureProtocol) (rs : RuntimeSealedScope)
    (extra : WitnessEntry) :
    dictionaryExtend (protocolToWitnessDictionary p rs) extra = .error .dictionarySealed := by
  simp [protocolToWitnessDictionary, dictionaryExtend]

/-! ## Unified Subjective Specializer Specificity & Combination Guards -/

inductive SpecializerKind where
  | anySpec
  | prototypeSpec
  | predicateSpec
  | eqlSpec
deriving Repr, DecidableEq

def specializerRank : SpecializerKind → Nat
  | .anySpec => 0
  | .prototypeSpec => 1
  | .predicateSpec => 2
  | .eqlSpec => 3

/-- Generalized specializer specificity strictly orders `eql > predicate > prototype > any`. -/
theorem subjective_specializer_eql_dominates_predicate_and_proto :
    specializerRank .eqlSpec > specializerRank .predicateSpec ∧
    specializerRank .predicateSpec > specializerRank .prototypeSpec ∧
    specializerRank .prototypeSpec > specializerRank .anySpec := by
  decide

def runGuardedCombination (guard : Nat → Bool) (onReject : Nat → Nat)
    (wrapped : Nat → Nat) (arg : Nat) : Nat :=
  if guard arg then wrapped arg else onReject arg

/-- `guard-combination` fails closed when its guard returns `false`, returning the
rejection handler's value without depending on the wrapped combination. -/
theorem guarded_combination_rejects_failing_predicate (guard : Nat → Bool)
    (onReject wrapped1 wrapped2 : Nat → Nat) (arg : Nat)
    (hFail : guard arg = false) :
    runGuardedCombination guard onReject wrapped1 arg = onReject arg ∧
    runGuardedCombination guard onReject wrapped1 arg =
      runGuardedCombination guard onReject wrapped2 arg := by
  simp [runGuardedCombination, hFail]

end YuanxuProof.FeatureSystem.FamilyAndDictionary
