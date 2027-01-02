-- SPDX-FileCopyrightText: 2026 tao3k team and Contributors
--
-- SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

import YuanxuProof.FeatureSystem.Extension

/-! Formal verification of Yuanxu's Runtime Scope Bridge, Orthogonal Feature
Protocols, and Pure Functional Subjective Profile Dispatch:
- `module-system/feature/scope.ss` + `module-system/source/link.ss`
- `module-system/feature/protocol.ss` (backed by `gerbil-poo` `OrthogonalProtocol`
  & `SubjectiveGeneric`)

Key invariants proved (zero `sorryAx`, zero `native_decide`, zero `partial`):
- `sealed_core_refuses_unconstrained_refine`: when Core declares `extension-points:`,
  any feature carrying an unconstrained `refine:` hook fails closed.
- `default_closed_rejects_unannounced_declarative_write`: when Core omits
  `extension-points:`, any declarative `extends:`/`over:` write fails closed.
- `declarative_scope_compose_verb_sound`: `over:` on non-`override` or `extends:`
  on `override` fails closed at link time.
- `declarative_scope_compose_preserves_sealed_slots`: every sealed Core slot absent
  from `extension-points:` retains its exact baseline value across `linkFeatures`.
- `orthogonal_protocol_preserves_core_slots`: orthogonal protocol extension and
  dispatch leave Core's sealed slot map byte-for-byte unchanged.
- `orthogonal_protocol_refuses_inactive_feature`: invoking a protocol operation
  owned by an inactive/withdrawn feature fails closed (`inactiveFeatureProtocol`).
- `orthogonal_protocol_core_always_callable`: Core-owned protocol operations remain
  callable even when all optional features are withdrawn.
- `subjective_profile_nested_restores_ambient`: nested `with-profile` transitions
  restore the outer ambient profile stack identically with zero ambient leakage.
- `subjective_profile_fallback_to_core`: unregistered profile tags deterministically
  fall back to Core's baseline handler.
- `subjective_profile_override_selected`: registering a profile handler affects
  only that profile tag and preserves all other profile tags. -/

namespace YuanxuProof.FeatureSystem.SealedScopeBridge

open YuanxuProof.FeatureSystem.Extension

/-! ## Runtime Linker Scope Bridge (`feature/scope.ss` + `source/link.ss`) -/

inductive WriteVerb where
  | extendsVerb
  | overVerb
deriving Repr, DecidableEq

structure TaggedContrib where
  contrib : FeatureContrib
  verb : WriteVerb
deriving Repr, DecidableEq

structure RuntimeFeatureDecl where
  featureId : Nat
  hasRefine : Bool
  writes : List TaggedContrib
deriving Repr, DecidableEq

inductive BridgeError where
  | unconstrainedRefineForbidden (featureId : Nat)
  | sealedSlotOverrideForbidden (slot : Nat)
  | verbPolicyMismatch (featureId : Nat) (slot : Nat)
  | extensionError (err : ExtError)
deriving Repr, DecidableEq

def verbAllowedForPolicy : WriteVerb → ExtPolicy → Bool
  | .extendsVerb, .append => true
  | .extendsVerb, .union => true
  | .extendsVerb, .merge => true
  | .extendsVerb, .override => false
  | .overVerb, .override => true
  | .overVerb, _ => false

def checkNoRefine : List RuntimeFeatureDecl → Except BridgeError Unit
  | [] => .ok ()
  | f :: rest =>
      if f.hasRefine then .error (.unconstrainedRefineForbidden f.featureId)
      else checkNoRefine rest

def checkNoDeclarativeWrites : List RuntimeFeatureDecl → Except BridgeError Unit
  | [] => .ok ()
  | f :: rest =>
      match f.writes with
      | [] => checkNoDeclarativeWrites rest
      | w :: _ => .error (.sealedSlotOverrideForbidden w.contrib.slot)

def checkTaggedWrite (points : List ExtPoint) (w : TaggedContrib) : Except BridgeError Unit :=
  match policyOf points w.contrib.slot with
  | none => .error (.sealedSlotOverrideForbidden w.contrib.slot)
  | some pol =>
      if verbAllowedForPolicy w.verb pol then .ok ()
      else .error (.verbPolicyMismatch w.contrib.featureId w.contrib.slot)

def checkTaggedWrites (points : List ExtPoint) : List TaggedContrib → Except BridgeError Unit
  | [] => .ok ()
  | w :: rest =>
      match checkTaggedWrite points w with
      | .error e => .error e
      | .ok () => checkTaggedWrites points rest

def collectTaggedWrites : List RuntimeFeatureDecl → List TaggedContrib
  | [] => []
  | f :: rest => f.writes ++ collectTaggedWrites rest

def linkFeatures (points? : Option (List ExtPoint))
    (causalBefore : Nat → Nat → Bool)
    (core : Scope)
    (decls : List RuntimeFeatureDecl) : Except BridgeError Scope :=
  match points? with
  | none =>
      match checkNoDeclarativeWrites decls with
      | .error e => .error e
      | .ok () => .ok core
  | some points =>
      match checkNoRefine decls with
      | .error e => .error e
      | .ok () =>
          let allTagged := collectTaggedWrites decls
          match checkTaggedWrites points allTagged with
          | .error e => .error e
          | .ok () =>
              match composeScope points causalBefore core (allTagged.map (·.contrib)) with
              | .error e => .error (.extensionError e)
              | .ok final => .ok final

theorem checkNoRefine_mem_refused (decls : List RuntimeFeatureDecl) (f : RuntimeFeatureDecl)
    (hMem : f ∈ decls) (hRef : f.hasRefine = true) :
    ∃ badId, checkNoRefine decls = .error (.unconstrainedRefineForbidden badId) := by
  induction decls with
  | nil => cases hMem
  | cons d rest ih =>
      unfold checkNoRefine
      by_cases hd : d.hasRefine = true
      · simp [hd]
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hMem with rfl | hTail
        · exact absurd hRef hd
        · exact ih hTail

/-- Any Core declaring `extension-points:` refuses unconstrained `refine:`. -/
theorem sealed_core_refuses_unconstrained_refine
    (points : List ExtPoint) (causalBefore : Nat → Nat → Bool)
    (core : Scope) (decls : List RuntimeFeatureDecl) (f : RuntimeFeatureDecl)
    (hMem : f ∈ decls) (hRef : f.hasRefine = true) :
    ∃ badId, linkFeatures (some points) causalBefore core decls =
      .error (.unconstrainedRefineForbidden badId) := by
  obtain ⟨badId, hErr⟩ := checkNoRefine_mem_refused decls f hMem hRef
  exact ⟨badId, by simp [linkFeatures, hErr]⟩

theorem checkNoDeclarativeWrites_mem_refused (decls : List RuntimeFeatureDecl)
    (f : RuntimeFeatureDecl) (w : TaggedContrib)
    (hMem : f ∈ decls) (hW : w ∈ f.writes) :
    ∃ badSlot, checkNoDeclarativeWrites decls = .error (.sealedSlotOverrideForbidden badSlot) := by
  induction decls with
  | nil => cases hMem
  | cons d rest ih =>
      unfold checkNoDeclarativeWrites
      cases hw : d.writes with
      | nil =>
          rcases List.mem_cons.mp hMem with rfl | hTail
          · rw [hw] at hW
            cases hW
          · exact ih hTail
      | cons w0 _ =>
          exact ⟨w0.contrib.slot, rfl⟩

/-- Default-closed Core omitting `extension-points:` refuses declarative writes. -/
theorem default_closed_rejects_unannounced_declarative_write
    (causalBefore : Nat → Nat → Bool)
    (core : Scope) (decls : List RuntimeFeatureDecl)
    (f : RuntimeFeatureDecl) (w : TaggedContrib)
    (hMem : f ∈ decls) (hW : w ∈ f.writes) :
    ∃ badSlot, linkFeatures none causalBefore core decls =
      .error (.sealedSlotOverrideForbidden badSlot) := by
  obtain ⟨badSlot, hErr⟩ := checkNoDeclarativeWrites_mem_refused decls f w hMem hW
  exact ⟨badSlot, by simp [linkFeatures, hErr]⟩

theorem mem_collectTaggedWrites {f : RuntimeFeatureDecl} {w : TaggedContrib}
    {decls : List RuntimeFeatureDecl} (hF : f ∈ decls) (hW : w ∈ f.writes) :
    w ∈ collectTaggedWrites decls := by
  induction decls with
  | nil => cases hF
  | cons d rest ih =>
      unfold collectTaggedWrites
      rcases List.mem_cons.mp hF with rfl | hTail
      · exact List.mem_append_left _ hW
      · exact List.mem_append_right _ (ih hTail)

theorem checkTaggedWrites_ok_of_mem (points : List ExtPoint) (ws : List TaggedContrib)
    (hOk : checkTaggedWrites points ws = .ok ()) (w : TaggedContrib) (hMem : w ∈ ws) :
    checkTaggedWrite points w = .ok () := by
  induction ws with
  | nil => cases hMem
  | cons x rest ih =>
      unfold checkTaggedWrites at hOk
      cases hX : checkTaggedWrite points x with
      | error e => simp [hX] at hOk
      | ok u =>
          simp only [hX] at hOk
          rcases List.mem_cons.mp hMem with rfl | hTail
          · exact hX
          · exact ih hOk hTail

/-- An admitted declarative composition guarantees every write's verb matches
its declared `ExtPolicy` (so `over:` cannot mutate `append`/`union`/`merge` slots and
`extends:` cannot silently replace an `override` slot). -/
theorem declarative_scope_compose_verb_sound
    (points : List ExtPoint) (causalBefore : Nat → Nat → Bool)
    (core final : Scope) (decls : List RuntimeFeatureDecl)
    (hOk : linkFeatures (some points) causalBefore core decls = .ok final)
    (f : RuntimeFeatureDecl) (w : TaggedContrib)
    (hF : f ∈ decls) (hW : w ∈ f.writes) :
    ∃ pol, policyOf points w.contrib.slot = some pol ∧ verbAllowedForPolicy w.verb pol = true := by
  unfold linkFeatures at hOk
  cases hRef : checkNoRefine decls with
  | error e => simp [hRef] at hOk
  | ok _ =>
      simp only [hRef] at hOk
      cases hTag : checkTaggedWrites points (collectTaggedWrites decls) with
      | error e => simp [hTag] at hOk
      | ok _ =>
          have hOne := checkTaggedWrites_ok_of_mem points (collectTaggedWrites decls) hTag w
            (mem_collectTaggedWrites hF hW)
          unfold checkTaggedWrite at hOne
          cases hPol : policyOf points w.contrib.slot with
          | none => simp [hPol] at hOne
          | some pol =>
              simp only [hPol] at hOne
              cases hVerb : verbAllowedForPolicy w.verb pol with
              | false => simp [hVerb] at hOne
              | true => exact ⟨pol, rfl, hVerb⟩

/-- Every sealed Core slot absent from `extension-points:` is preserved
verbatim by `linkFeatures`. -/
theorem declarative_scope_compose_preserves_sealed_slots
    (points : List ExtPoint) (causalBefore : Nat → Nat → Bool)
    (core final : Scope) (decls : List RuntimeFeatureDecl)
    (hOk : linkFeatures (some points) causalBefore core decls = .ok final)
    (s : Nat) (hSealed : policyOf points s = none) :
    alistGet final.slots s = alistGet core.slots s := by
  unfold linkFeatures at hOk
  cases hRef : checkNoRefine decls with
  | error e => simp [hRef] at hOk
  | ok _ =>
      simp only [hRef] at hOk
      cases hTag : checkTaggedWrites points (collectTaggedWrites decls) with
      | error e => simp [hTag] at hOk
      | ok _ =>
          simp only [hTag] at hOk
          cases hComp : composeScope points causalBefore core
              ((collectTaggedWrites decls).map (·.contrib)) with
          | error e => simp [hComp] at hOk
          | ok res =>
              simp only [hComp, Except.ok.injEq] at hOk
              subst hOk
              exact sealed_slots_preserved points causalBefore core res
                ((collectTaggedWrites decls).map (·.contrib)) hComp s hSealed

/-! ## Orthogonal Feature Protocols (`feature/protocol.ss` / `OrthogonalProtocol`) -/

inductive ProtocolOwner where
  | core
  | feature (featureId : Nat)
deriving Repr, DecidableEq

structure ProtocolOp where
  opId : Nat
  owner : ProtocolOwner
  result : Nat
deriving Repr, DecidableEq

structure FeatureProtocol where
  ops : List ProtocolOp
deriving Repr, DecidableEq

structure RuntimeSealedScope where
  scope : Scope
  activeFeatures : List Nat
deriving Repr, DecidableEq

inductive ProtocolError where
  | unknownOp (opId : Nat)
  | inactiveFeatureProtocol (opId : Nat) (featureId : Nat)
deriving Repr, DecidableEq

def extendProtocol (p : FeatureProtocol) (op : ProtocolOp) : FeatureProtocol :=
  { ops := op :: p.ops.filter (fun existing => existing.opId != op.opId) }

def findProtocolOp : List ProtocolOp → Nat → Option ProtocolOp
  | [], _ => none
  | op :: rest, target => if op.opId == target then some op else findProtocolOp rest target

def invokeProtocol (p : FeatureProtocol) (rs : RuntimeSealedScope) (opId : Nat) :
    Except ProtocolError (Nat × RuntimeSealedScope) :=
  match findProtocolOp p.ops opId with
  | none => .error (.unknownOp opId)
  | some op =>
      match op.owner with
      | .core => .ok (op.result, rs)
      | .feature fid =>
          if fid ∈ rs.activeFeatures then .ok (op.result, rs)
          else .error (.inactiveFeatureProtocol opId fid)

/-- Orthogonal protocol dispatch never mutates Core's sealed slot map. -/
theorem orthogonal_protocol_preserves_core_slots
    (p : FeatureProtocol) (rs rs' : RuntimeSealedScope) (opId out : Nat)
    (hOk : invokeProtocol p rs opId = .ok (out, rs')) :
    rs'.scope = rs.scope := by
  unfold invokeProtocol at hOk
  cases hFind : findProtocolOp p.ops opId with
  | none => simp [hFind] at hOk
  | some op =>
      simp only [hFind] at hOk
      cases hOwn : op.owner with
      | core =>
          simp only [hOwn, Except.ok.injEq, Prod.mk.injEq] at hOk
          exact hOk.2.symm ▸ rfl
      | feature fid =>
          simp only [hOwn] at hOk
          by_cases hAct : fid ∈ rs.activeFeatures
          · simp only [hAct, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hOk
            exact hOk.2.symm ▸ rfl
          · simp [hAct] at hOk

/-- Operations registered by an inactive or withdrawn feature fail closed. -/
theorem orthogonal_protocol_refuses_inactive_feature
    (p : FeatureProtocol) (rs : RuntimeSealedScope) (opId fid res : Nat)
    (hInactive : fid ∉ rs.activeFeatures) :
    invokeProtocol (extendProtocol p { opId := opId, owner := .feature fid, result := res }) rs opId =
      .error (.inactiveFeatureProtocol opId fid) := by
  simp [invokeProtocol, extendProtocol, findProtocolOp, hInactive]

/-- Core-owned protocol operations dispatch regardless of active features. -/
theorem orthogonal_protocol_core_always_callable
    (p : FeatureProtocol) (rs : RuntimeSealedScope) (opId res : Nat) :
    invokeProtocol (extendProtocol p { opId := opId, owner := .core, result := res }) rs opId =
      .ok (res, rs) := by
  simp [invokeProtocol, extendProtocol, findProtocolOp]

/-! ## Pure Functional Subjective Profile Dispatch (`SubjectiveGeneric`) -/

structure ProfileDispatch where
  coreFallback : Nat → Nat
  handlers : List (Nat × (Nat → Nat))

def lookupProfileHandler : List (Nat × (Nat → Nat)) → Nat → Option (Nat → Nat)
  | [], _ => none
  | (tag, fn) :: rest, target => if tag == target then some fn else lookupProfileHandler rest target

def registerProfileHandler (d : ProfileDispatch) (profileTag : Nat) (fn : Nat → Nat) :
    ProfileDispatch :=
  { d with handlers := (profileTag, fn) :: d.handlers }

def dispatchProfile (d : ProfileDispatch) (profileTag : Nat) (arg : Nat) : Nat :=
  match lookupProfileHandler d.handlers profileTag with
  | some fn => fn arg
  | none => d.coreFallback arg

def currentProfileOr (defaultProfile : Nat) : List Nat → Nat
  | [] => defaultProfile
  | top :: _ => top

def runNestedProfile (d : ProfileDispatch) (ambient : List Nat)
    (innerProfile : Nat) (arg : Nat) : Nat × List Nat :=
  let entered := innerProfile :: ambient
  let result := dispatchProfile d (currentProfileOr innerProfile entered) arg
  (result, entered.tail)

/-- Nested `with-profile` transitions restore the outer ambient profile stack
identically, guaranteeing zero ambient leakage across profile scopes. -/
theorem subjective_profile_nested_restores_ambient
    (d : ProfileDispatch) (ambient : List Nat) (innerProfile arg : Nat) :
    (runNestedProfile d ambient innerProfile arg).2 = ambient ∧
    (runNestedProfile d ambient innerProfile arg).1 = dispatchProfile d innerProfile arg := by
  simp [runNestedProfile, currentProfileOr]

/-- Unregistered profile tags deterministically fall back to Core's baseline. -/
theorem subjective_profile_fallback_to_core
    (d : ProfileDispatch) (profileTag arg : Nat)
    (hUnreg : lookupProfileHandler d.handlers profileTag = none) :
    dispatchProfile d profileTag arg = d.coreFallback arg := by
  simp [dispatchProfile, hUnreg]

/-- Registering a handler for `profileTag` selects it for `profileTag`
and leaves all other profile tags (`other ≠ profileTag`) unaffected. -/
theorem subjective_profile_override_selected
    (d : ProfileDispatch) (profileTag other arg : Nat) (fn : Nat → Nat)
    (hNe : profileTag ≠ other) :
    dispatchProfile (registerProfileHandler d profileTag fn) profileTag arg = fn arg ∧
    dispatchProfile (registerProfileHandler d profileTag fn) other arg =
      dispatchProfile d other arg := by
  have hbeq : (profileTag == other) = false := beq_false_of_ne hNe
  constructor
  · simp [dispatchProfile, registerProfileHandler, lookupProfileHandler]
  · simp [dispatchProfile, registerProfileHandler, lookupProfileHandler, hbeq]

end YuanxuProof.FeatureSystem.SealedScopeBridge
