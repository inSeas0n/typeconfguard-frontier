import TypeConfGuard.IFCLatticeCore

/-!
# TypeConfGuard.RealIdealEmulation

Constructive Pure-Init Lean 4.37.0 formalization of Real-Ideal Type-Confusion Security
(`arXiv:2611.20298`) for MCP tool boundaries and smart contracts:
- Runtime `BoundaryCheck` enforcing type-tag equality, IFC flow order, and non-reentrancy.
- Real guarded small-step semantics against unrestricted ill-typed attackers.
- Ideal well-typed small-step semantics over `IdealInput` witnesses.
- Theorem TC2: Exact single-step and multi-step Real-Ideal Type-Confusion Emulation.
- Refutations of BUG1a (spoofed tag / confused deputy) and BUG1b (locked reentrancy).

Zero Mathlib, zero `sorryAx`, zero `native_decide`, zero `bv_decide`, zero `grind`,
and strictly zero `Classical.choice`.
-/

namespace TypeConfGuard

/-- Kernel-GMP-accelerated constructive `Nat` equality boolean check (0 axioms). -/
abbrev natEqBool (m n : Nat) : Bool := Nat.beq m n

theorem natEqBool_eq_true_iff : ∀ m n : Nat, natEqBool m n = true ↔ m = n
  | 0, 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | _ + 1, 0 => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | 0, _ + 1 => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | m + 1, n + 1 =>
    let ih := natEqBool_eq_true_iff m n
    ⟨fun h => congrArg Nat.succ (ih.mp h),
     fun h => ih.mpr (Nat.succ.inj h)⟩

/-- Expected boundary policy at a trusted MCP tool or smart-contract entry point. -/
structure BoundarySpec where
  expectedTag : Nat
  sinkLabel : SecLabel
  forbidReentrant : Bool
deriving DecidableEq, Repr, BEq

/-- Concrete untrusted runtime payload supplied by an unrestricted real attacker. -/
structure RuntimePayload where
  actualTag : Nat
  payloadLabel : SecLabel
  isReentrant : Bool
  payloadValue : Nat
deriving DecidableEq, Repr, BEq

/-- Trusted host / contract execution state. -/
structure HostState where
  stateHash : Nat
  locked : Bool
  stepCount : Nat
deriving DecidableEq, Repr, BEq

/-- Propositional runtime boundary guard invariant. -/
def BoundaryCheck (spec : BoundarySpec) (locked : Bool) (p : RuntimePayload) : Prop :=
  p.actualTag = spec.expectedTag ∧
  flowLe p.payloadLabel spec.sinkLabel ∧
  ¬(spec.forbidReentrant = true ∧ locked = true ∧ p.isReentrant = true)

/-- Executable fail-closed runtime boundary check. -/
def boundaryCheckBool (spec : BoundarySpec) (locked : Bool) (p : RuntimePayload) : Bool :=
  natEqBool p.actualTag spec.expectedTag &&
  flowLeBool p.payloadLabel spec.sinkLabel &&
  !(spec.forbidReentrant && locked && p.isReentrant)

theorem boundaryCheckBool_eq_true_iff (spec : BoundarySpec) (locked : Bool) (p : RuntimePayload) :
    boundaryCheckBool spec locked p = true ↔ BoundaryCheck spec locked p := by
  unfold boundaryCheckBool BoundaryCheck
  constructor
  · intro h
    have h1 := (bool_and_eq_true_iff _ _).mp h
    have h2 := (bool_and_eq_true_iff _ _).mp h1.1
    have htag : p.actualTag = spec.expectedTag := (natEqBool_eq_true_iff _ _).mp h2.1
    have hflow : flowLe p.payloadLabel spec.sinkLabel := (flowLeBool_eq_true_iff _ _).mp h2.2
    have hre : ¬(spec.forbidReentrant = true ∧ locked = true ∧ p.isReentrant = true) := by
      intro hbad
      have h3 : (spec.forbidReentrant && locked && p.isReentrant) = true := by
        rw [hbad.1, hbad.2.1, hbad.2.2]
        rfl
      have hnot := h1.2
      rw [h3] at hnot
      cases hnot
    exact ⟨htag, hflow, hre⟩
  · intro h
    apply (bool_and_eq_true_iff _ _).mpr
    constructor
    · apply (bool_and_eq_true_iff _ _).mpr
      exact ⟨(natEqBool_eq_true_iff _ _).mpr h.1, (flowLeBool_eq_true_iff _ _).mpr h.2.1⟩
    · cases hf : spec.forbidReentrant <;> cases hl : locked <;> cases hr : p.isReentrant
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact False.elim (h.2.2 ⟨hf, hl, hr⟩)

/-- Well-typed, IFC-safe, non-reentrant input available only to an ideal attacker. -/
structure IdealInput (spec : BoundarySpec) (locked : Bool) where
  payload : RuntimePayload
  admissible : BoundaryCheck spec locked payload

/-- Action space of an ideal well-typed attacker: either abort/trap or submit a valid `IdealInput`. -/
inductive IdealAction (spec : BoundarySpec) (locked : Bool) where
  | abortTrap
  | submit (inp : IdealInput spec locked)

/-- Small-step outcome: fail-closed `typeTrap` preserving state, or `accepted` with updated state. -/
inductive StepOutcome where
  | typeTrap (st : HostState)
  | accepted (st : HostState) (outVal : Nat)
deriving DecidableEq, Repr, BEq

/-- Real guarded small-step transition facing an arbitrary unrestricted attacker payload `p`. -/
def realGuardedStepAux (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st : HostState) (p : RuntimePayload) : Bool → StepOutcome
  | true =>
    let res := hostFn st p
    .accepted res.1 res.2
  | false => .typeTrap st

def realGuardedStep (spec : BoundarySpec)
    (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st : HostState) (p : RuntimePayload) : StepOutcome :=
  realGuardedStepAux hostFn st p (boundaryCheckBool spec st.locked p)

/-- Ideal small-step transition facing a strictly well-typed ideal attacker action. -/
def idealStep (spec : BoundarySpec)
    (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st : HostState) (act : IdealAction spec st.locked) : StepOutcome :=
  match act with
  | .abortTrap => .typeTrap st
  | .submit inp =>
    let res := hostFn st inp.payload
    .accepted res.1 res.2

/-- Constructive real-to-ideal attacker simulator (emulation witness, 0 axioms). -/
def emulateRealAttackerAux (spec : BoundarySpec) (st : HostState) (p : RuntimePayload) :
    (b : Bool) → boundaryCheckBool spec st.locked p = b → IdealAction spec st.locked
  | true, h => .submit ⟨p, (boundaryCheckBool_eq_true_iff spec st.locked p).mp h⟩
  | false, _ => .abortTrap

def emulateRealAttacker (spec : BoundarySpec) (st : HostState) (p : RuntimePayload) :
    IdealAction spec st.locked :=
  emulateRealAttackerAux spec st p (boundaryCheckBool spec st.locked p) rfl

private theorem real_ideal_emulation_aux (spec : BoundarySpec)
    (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st : HostState) (p : RuntimePayload)
    (b : Bool) (hb : boundaryCheckBool spec st.locked p = b) :
    realGuardedStepAux hostFn st p b =
      idealStep spec hostFn st (emulateRealAttackerAux spec st p b hb) := by
  cases b <;> rfl

/-- TC2 (Single-Step Real-Ideal Type-Confusion Emulation):
Every real guarded step against an unrestricted ill-typed attacker payload `p` produces
the exact same outcome as the ideal machine driven by `emulateRealAttacker`. -/
theorem real_ideal_emulation (spec : BoundarySpec)
    (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st : HostState) (p : RuntimePayload) :
    realGuardedStep spec hostFn st p =
      idealStep spec hostFn st (emulateRealAttacker spec st p) :=
  real_ideal_emulation_aux spec hostFn st p (boundaryCheckBool spec st.locked p) rfl

/-- Fail-closed zero-mutation guarantee: any rejected payload traps with zero state mutation. -/
theorem real_trap_preserves_state (spec : BoundarySpec)
    (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st : HostState) (p : RuntimePayload)
    (hfail : boundaryCheckBool spec st.locked p = false) :
    realGuardedStep spec hostFn st p = .typeTrap st := by
  unfold realGuardedStep
  rw [hfail]
  rfl

/-- Acceptance witness: any accepted real step implies the payload satisfied `BoundaryCheck`. -/
theorem real_accepted_implies_boundary_check (spec : BoundarySpec)
    (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st st' : HostState) (p : RuntimePayload) (v : Nat)
    (hacc : realGuardedStep spec hostFn st p = .accepted st' v) :
    BoundaryCheck spec st.locked p := by
  unfold realGuardedStep at hacc
  cases h : boundaryCheckBool spec st.locked p with
  | true => exact (boundaryCheckBool_eq_true_iff spec st.locked p).mp h
  | false =>
    rw [h] at hacc
    dsimp only [realGuardedStepAux] at hacc
    cases hacc

/-- Multi-step real trace execution: stops fail-closed on trap or advances on acceptance. -/
def realRunTrace (spec : BoundarySpec)
    (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st : HostState) : List RuntimePayload → HostState × List StepOutcome
  | [] => (st, [])
  | p :: ps =>
    match realGuardedStep spec hostFn st p with
    | .typeTrap st0 =>
      let res := realRunTrace spec hostFn st0 ps
      (res.1, .typeTrap st0 :: res.2)
    | .accepted st1 v =>
      let res := realRunTrace spec hostFn st1 ps
      (res.1, .accepted st1 v :: res.2)

/-- Multi-step ideal trace execution driven by the constructive emulator at each step. -/
def idealRunTrace (spec : BoundarySpec)
    (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st : HostState) : List RuntimePayload → HostState × List StepOutcome
  | [] => (st, [])
  | p :: ps =>
    match idealStep spec hostFn st (emulateRealAttacker spec st p) with
    | .typeTrap st0 =>
      let res := idealRunTrace spec hostFn st0 ps
      (res.1, .typeTrap st0 :: res.2)
    | .accepted st1 v =>
      let res := idealRunTrace spec hostFn st1 ps
      (res.1, .accepted st1 v :: res.2)

/-- TC2 (Multi-Step Trace Emulation):
Real guarded multi-step traces equal emulated ideal multi-step traces for every call sequence. -/
theorem real_ideal_trace_emulation (spec : BoundarySpec)
    (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st : HostState) (ps : List RuntimePayload) :
    realRunTrace spec hostFn st ps = idealRunTrace spec hostFn st ps := by
  induction ps generalizing st with
  | nil => rfl
  | cons p ps ih =>
    dsimp only [realRunTrace, idealRunTrace]
    rw [real_ideal_emulation spec hostFn st p]
    cases idealStep spec hostFn st (emulateRealAttacker spec st p) with
    | typeTrap st0 =>
      dsimp only
      rw [ih st0]
    | accepted st1 v =>
      dsimp only
      rw [ih st1]

/-- BUG1a Refutation (Confused Deputy / Spoofed Type Tag):
Any payload with `actualTag ≠ expectedTag` is rejected and traps fail-closed. -/
theorem bug1a_spoofed_tag_traps (spec : BoundarySpec)
    (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st : HostState) (p : RuntimePayload)
    (hne : p.actualTag ≠ spec.expectedTag) :
    realGuardedStep spec hostFn st p = .typeTrap st := by
  apply real_trap_preserves_state
  cases h : boundaryCheckBool spec st.locked p with
  | false => rfl
  | true =>
    exact False.elim (hne ((boundaryCheckBool_eq_true_iff spec st.locked p).mp h).1)

/-- Concrete BUG1a witness (`ty_act = 2 != ty_exp = 1`). -/
theorem bug1a_concrete_tag2_vs_tag1 :
    boundaryCheckBool ⟨1, SecLabel.bot, true⟩ false ⟨2, SecLabel.bot, false, 42⟩ = false := rfl

/-- BUG1b Refutation (Reentrant Callback in Locked Critical Section):
Any reentrant payload arriving when `forbidReentrant = true` and `locked = true` traps fail-closed. -/
theorem bug1b_reentrant_locked_traps (spec : BoundarySpec)
    (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st : HostState) (p : RuntimePayload)
    (hf : spec.forbidReentrant = true)
    (hl : st.locked = true)
    (hr : p.isReentrant = true) :
    realGuardedStep spec hostFn st p = .typeTrap st := by
  apply real_trap_preserves_state
  cases h : boundaryCheckBool spec st.locked p with
  | false => rfl
  | true =>
    exact False.elim (((boundaryCheckBool_eq_true_iff spec st.locked p).mp h).2.2 ⟨hf, hl, hr⟩)

/-- Concrete BUG1b witness (`locked = true`, `isReentrant = true`). -/
theorem bug1b_concrete_reentrant_traps :
    boundaryCheckBool ⟨1, SecLabel.bot, true⟩ true ⟨1, SecLabel.bot, true, 99⟩ = false := rfl

/-- BUG4 Boundary Refutation: Untrusted payload cannot enter a trusted boundary sink. -/
theorem bug4_boundary_rejects_untrusted (spec : BoundarySpec)
    (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st : HostState) (p : RuntimePayload)
    (hsink : spec.sinkLabel.taint = .trusted)
    (hp : p.payloadLabel.taint = .untrusted) :
    realGuardedStep spec hostFn st p = .typeTrap st := by
  apply real_trap_preserves_state
  cases h : boundaryCheckBool spec st.locked p with
  | false => rfl
  | true =>
    have hflow := ((boundaryCheckBool_eq_true_iff spec st.locked p).mp h).2.1
    have ht := hflow.2
    rw [hp, hsink] at ht
    exact False.elim ht

end TypeConfGuard
