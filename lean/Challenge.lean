import TypeConfGuard

/-!
# The Theorems of TypeConfGuard, Restated, and Their Axioms (`Challenge.lean`)

`lake build` builds this file. Structured after the Palomar / minimal-import `Challenge.lean`
convention (Pure `Init`-only Lean 4.37.0, `0` Mathlib):
- Each definitional `example` shows by `rfl` how every predicate and operator used by the main
  theorems unfolds into primitive Lean `Init` types (`Prop`, `Bool`, `Nat`, `Option`, `List`).
- Each theorem `example` restates all 28 audited headline theorems across all five core modules
  and theorem families (`TC1`–`TC5`, `BUG1a`–`BUG5` refutations, constructive inhabitation, and
  executable certificate refinement) with their full un-abbreviated types.
- Every `#guard_msgs` block fails the build unless every audited theorem matches its exact live
  axiom footprint strictly within `{propext}` (`17` zero-axiom, `11` `[propext]`-only;
  `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `Lean.ofReduceBool`,
  `0` `Lean.trustCompiler`, `0` custom axioms).
-/

open TypeConfGuard

namespace TypeConfGuard.Challenge

/-! ## Definitions (Definitional Unfolding Checks) -/

example : Conf.toNat .low = 0 ∧ Conf.toNat .high = 1 := ⟨rfl, rfl⟩
example : Conf.le .low .low = True ∧ Conf.le .low .high = True ∧
    Conf.le .high .high = True ∧ Conf.le .high .low = False :=
  ⟨rfl, rfl, rfl, rfl⟩
example : Conf.leBool .low .high = true ∧ Conf.leBool .high .low = false := ⟨rfl, rfl⟩

example : Taint.toNat .trusted = 0 ∧ Taint.toNat .untrusted = 1 := ⟨rfl, rfl⟩
example : Taint.le .trusted .trusted = True ∧ Taint.le .trusted .untrusted = True ∧
    Taint.le .untrusted .untrusted = True ∧ Taint.le .untrusted .trusted = False :=
  ⟨rfl, rfl, rfl, rfl⟩
example : Taint.leBool .trusted .untrusted = true ∧ Taint.leBool .untrusted .trusted = false :=
  ⟨rfl, rfl⟩

example (a b : SecLabel) :
    flowLe a b = (Conf.le a.conf b.conf ∧ Taint.le a.taint b.taint) := rfl
example (a b : SecLabel) :
    flowLeBool a b = (Conf.leBool a.conf b.conf && Taint.leBool a.taint b.taint) := rfl
example (a b : SecLabel) :
    SecLabel.join a b = ⟨Conf.join a.conf b.conf, Taint.join a.taint b.taint⟩ := rfl
example : SecLabel.bot = ⟨.low, .trusted⟩ ∧ SecLabel.top = ⟨.high, .untrusted⟩ := ⟨rfl, rfl⟩

example (m n : Nat) : natEqBool m n = Nat.beq m n := rfl
example (m n : Nat) : natLeBool m n = Nat.ble m n := rfl

example (spec : BoundarySpec) (locked : Bool) (p : RuntimePayload) :
    BoundaryCheck spec locked p =
      (p.actualTag = spec.expectedTag ∧
       flowLe p.payloadLabel spec.sinkLabel ∧
       ¬(spec.forbidReentrant = true ∧ locked = true ∧ p.isReentrant = true)) := rfl

example (spec : BoundarySpec) (locked : Bool) (p : RuntimePayload) :
    boundaryCheckBool spec locked p =
      (natEqBool p.actualTag spec.expectedTag &&
       flowLeBool p.payloadLabel spec.sinkLabel &&
       !(spec.forbidReentrant && locked && p.isReentrant)) := rfl

example (spec : BoundarySpec) (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st : HostState) (p : RuntimePayload) :
    realGuardedStep spec hostFn st p =
      realGuardedStepAux hostFn st p (boundaryCheckBool spec st.locked p) := rfl

example (spec : BoundarySpec) (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st : HostState) :
    idealStep spec hostFn st .abortTrap = .typeTrap st := rfl

example (spec : BoundarySpec) (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st : HostState) (inp : IdealInput spec st.locked) :
    idealStep spec hostFn st (.submit inp) =
      let res := hostFn st inp.payload
      .accepted res.1 res.2 := rfl

example (spec : BoundarySpec) (st : HostState) (p : RuntimePayload) :
    emulateRealAttacker spec st p =
      emulateRealAttackerAux spec st p (boundaryCheckBool spec st.locked p) rfl := rfl

example (spec : BoundarySpec) (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st : HostState) :
    realRunTrace spec hostFn st [] = (st, []) ∧
    idealRunTrace spec hostFn st [] = (st, []) := ⟨rfl, rfl⟩

example : Bits.zero 0 = .nil := rfl
example (k : Nat) : Bits.zero (k + 1) = .cons false (Bits.zero k) := rfl
example {k : Nat} (a b : Bool) (as bs : Bits k) :
    Bits.or (.cons a as) (.cons b bs) = .cons (a || b) (Bits.or as bs) := rfl
example {k : Nat} (a b : Bool) (as bs : Bits k) :
    Bits.andNot (.cons a as) (.cons b bs) = .cons (a && !b) (Bits.andNot as bs) := rfl
example {k : Nat} (a b : Bool) (as bs : Bits k) :
    Bits.subBool (.cons a as) (.cons b bs) = ((!a || b) && Bits.subBool as bs) := rfl

example : CapGrade.one = ⟨Mask64.zero, 0⟩ := rfl
example (a b : CapGrade) :
    CapGrade.mul a b = ⟨Mask64.or a.mask b.mask, a.cost + b.cost⟩ := rfl
example (a b : CapGrade) :
    CapGrade.le a b = (Mask64.andNot a.mask b.mask = Mask64.zero ∧ a.cost ≤ b.cost) := rfl
example (a b : CapGrade) :
    CapGrade.leBool a b = (Mask64.subBool a.mask b.mask && natLeBool a.cost b.cost) := rfl
example (a b : CapGrade) :
    CapGrade.join a b = ⟨Mask64.or a.mask b.mask, CapGrade.natMax a.cost b.cost⟩ := rfl

example : LockGrade.wf .empty = True := rfl
example (lo hi : Nat) : LockGrade.wf (.span lo hi) = (lo ≤ hi) := rfl
example (lo1 hi1 lo2 hi2 : Nat) :
    LockGrade.le (.span lo1 hi1) (.span lo2 hi2) = (lo2 ≤ lo1 ∧ hi1 ≤ hi2 ∧ lo1 ≤ hi1) := rfl
example (lo1 hi1 lo2 hi2 : Nat) :
    LockGrade.seq? (.span lo1 hi1) (.span lo2 hi2) =
      (match natLeBool lo1 hi1 && natLeBool lo2 hi2 && natLeBool (hi1 + 1) lo2 with
       | true => some (.span lo1 hi2)
       | false => none) := rfl

example {α : Type} (n : Nat) : listGet? ([] : List α) n = none := rfl
example {α : Type} (x : α) (xs : List α) : listGet? (x :: xs) 0 = some x := rfl
example {α : Type} (x : α) (xs : List α) (n : Nat) : listGet? (x :: xs) (n + 1) = listGet? xs n := rfl

example (residual : CapGrade) (lockResidual : LockGrade) :
    treeCapSummary (.leaf residual lockResidual) = residual := rfl
example (opId : Nat) (opGrade : CapGrade) (opLock : LockGrade) (children : List EffTree) :
    treeCapSummary (.node opId opGrade opLock children) =
      CapGrade.mul opGrade (treeCapSummaryList children) := rfl
example : treeCapSummaryList [] = CapGrade.one := rfl
example (c : EffTree) (cs : List EffTree) :
    treeCapSummaryList (c :: cs) = CapGrade.join (treeCapSummary c) (treeCapSummaryList cs) := rfl

example (residual : CapGrade) (lockResidual : LockGrade) :
    eraseGrades (.leaf residual lockResidual) = .leaf := rfl
example (opId : Nat) (opGrade : CapGrade) (opLock : LockGrade) (children : List EffTree) :
    eraseGrades (.node opId opGrade opLock children) = .node opId (eraseGradesList children) := rfl

example (t : EffTree) : checkLockTree t = checkLockTreeAux .empty t := rfl
example (capBudget : CapGrade) (t : EffTree) :
    certifyEffectTree capBudget t = ((treeCapSummary t).leBool capBudget && checkLockTree t) := rfl
example (t : EffTree) (path : List Nat) :
    runGradedTrace t path = runGradedTraceAux .empty t path := rfl
example : runUngradedTrace .leaf [] = some [] := rfl

example (spec : BoundarySpec) (locked : Bool) (payload : RuntimePayload)
    (capBudget : CapGrade) (tree : EffTree) (samplePath : List Nat) :
    (evalCertificate spec locked payload capBudget tree samplePath).overallOk =
      (boundaryCheckBool spec locked payload &&
       (treeCapSummary tree).leBool capBudget &&
       checkLockTree tree &&
       optNatListEqBool
         (optMap (fun r => r.1) (runGradedTrace tree samplePath))
         (runUngradedTrace (eraseGrades tree) samplePath)) := rfl

/-! ## Theorem Family TC1: Two-Axis Constructive IFC Security Lattice (`IFCLatticeCore.lean`) -/

example (a b : SecLabel) : flowLeBool a b = true ↔ flowLe a b :=
  flowLeBool_eq_true_iff a b

example {a b c : SecLabel} (h1 : flowLe a b) (h2 : flowLe b c) : flowLe a c :=
  flowLe_trans h1 h2

example {a b c : SecLabel} (ha : flowLe a c) (hb : flowLe b c) :
    flowLe (SecLabel.join a b) c :=
  flowLe_join_lub ha hb

example (c1 c2 : Conf) : ¬ flowLe ⟨c1, .untrusted⟩ ⟨c2, .trusted⟩ :=
  bug4_untrusted_cannot_flow_to_trusted c1 c2

example (t1 t2 : Taint) : ¬ flowLe ⟨.high, t1⟩ ⟨.low, t2⟩ :=
  secret_cannot_flow_to_public t1 t2

/-! ## Theorem Family TC2: Real-Ideal Type-Confusion Emulation (`RealIdealEmulation.lean`) -/

example (spec : BoundarySpec) (locked : Bool) (p : RuntimePayload) :
    boundaryCheckBool spec locked p = true ↔ BoundaryCheck spec locked p :=
  boundaryCheckBool_eq_true_iff spec locked p

example (spec : BoundarySpec)
    (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st : HostState) (p : RuntimePayload) :
    realGuardedStep spec hostFn st p =
      idealStep spec hostFn st (emulateRealAttacker spec st p) :=
  real_ideal_emulation spec hostFn st p

example (spec : BoundarySpec)
    (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st : HostState) (p : RuntimePayload)
    (hfail : boundaryCheckBool spec st.locked p = false) :
    realGuardedStep spec hostFn st p = .typeTrap st :=
  real_trap_preserves_state spec hostFn st p hfail

example (spec : BoundarySpec)
    (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st st' : HostState) (p : RuntimePayload) (v : Nat)
    (hacc : realGuardedStep spec hostFn st p = .accepted st' v) :
    BoundaryCheck spec st.locked p :=
  real_accepted_implies_boundary_check spec hostFn st st' p v hacc

example (spec : BoundarySpec)
    (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st : HostState) (ps : List RuntimePayload) :
    realRunTrace spec hostFn st ps = idealRunTrace spec hostFn st ps :=
  real_ideal_trace_emulation spec hostFn st ps

example (spec : BoundarySpec)
    (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st : HostState) (p : RuntimePayload)
    (hne : p.actualTag ≠ spec.expectedTag) :
    realGuardedStep spec hostFn st p = .typeTrap st :=
  bug1a_spoofed_tag_traps spec hostFn st p hne

example (spec : BoundarySpec)
    (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st : HostState) (p : RuntimePayload)
    (hf : spec.forbidReentrant = true)
    (hl : st.locked = true)
    (hr : p.isReentrant = true) :
    realGuardedStep spec hostFn st p = .typeTrap st :=
  bug1b_reentrant_locked_traps spec hostFn st p hf hl hr

/-! ## Theorem Families TC3a & TC3b: 64-Bit `CapGrade` & `LockGrade` POMs (`TypedPOMAlgebra.lean`) -/

example (a b : CapGrade) : CapGrade.leBool a b = true ↔ CapGrade.le a b :=
  CapGrade.leBool_eq_true_iff a b

example (a b c : CapGrade) :
    CapGrade.mul (CapGrade.mul a b) c = CapGrade.mul a (CapGrade.mul b c) :=
  CapGrade.mul_assoc a b c

example {a a' b b' : CapGrade} (ha : CapGrade.le a a') (hb : CapGrade.le b b') :
    CapGrade.le (CapGrade.mul a b) (CapGrade.mul a' b') :=
  CapGrade.mul_mono ha hb

example {a b c : CapGrade} (ha : CapGrade.le a c) (hb : CapGrade.le b c) :
    CapGrade.le (CapGrade.join a b) c :=
  CapGrade.join_lub ha hb

example {a a' b b' c' : LockGrade}
    (ha : LockGrade.le a a') (hb : LockGrade.le b b') (hseq : LockGrade.seq? a' b' = some c') :
    ∃ c, LockGrade.seq? a b = some c ∧ LockGrade.le c c' :=
  LockGrade.seq_mono ha hb hseq

example {lo1 hi1 lo2 hi2 lo3 hi3 : Nat}
    (hw1 : lo1 ≤ hi1) (hw2 : lo2 ≤ hi2) (hw3 : lo3 ≤ hi3)
    (h12 : hi1 < lo2) (h23 : hi2 < lo3) :
    ¬ (hi3 < lo1) :=
  LockGrade.lock_strict_trans_no_cycle hw1 hw2 hw3 h12 h23

example {lo1 hi1 lo2 hi2 : Nat} {c : LockGrade}
    (h12 : LockGrade.seq? (.span lo1 hi1) (.span lo2 hi2) = some c) :
    LockGrade.seq? c (.span lo1 hi1) = none :=
  LockGrade.lock_composed_chain_no_cycle h12

example : LockGrade.seq? (.span 5 5) (.span 2 2) = none :=
  LockGrade.bug3_lock_inversion_rejected

/-! ## Theorem Families TC4a, TC4b & TC5: Flexibly Graded Effect Trees & Gate (`GradedEffectTrees.lean`) -/

example (capBudget : CapGrade) (t : EffTree) (path : List Nat)
    (ops : List Nat) (totalCap : CapGrade) (finalLock : LockGrade)
    (hcert : certifyEffectTree capBudget t = true)
    (hrun : runGradedTrace t path = some (ops, totalCap, finalLock)) :
    CapGrade.le totalCap capBudget ∧ finalLock.wf :=
  graded_tree_trace_sound capBudget t path ops totalCap finalLock hcert hrun

example (t : EffTree) (idx : Nat) :
    optMap (fun (opId, _, _, child) => (opId, eraseGrades child)) (gradedStep t idx) =
      ungradedStep (eraseGrades t) idx :=
  grade_erasure_step_commutes t idx

example (capBudget : CapGrade) (t : EffTree)
    (path : List Nat) (ops : List Nat)
    (hcert : certifyEffectTree capBudget t = true)
    (hungr : runUngradedTrace (eraseGrades t) path = some ops) :
    ∃ totalCap finalLock,
      runGradedTrace t path = some (ops, totalCap, finalLock) ∧
      CapGrade.le totalCap capBudget ∧
      finalLock.wf :=
  ungraded_runtime_sound_via_erasure capBudget t path ops hcert hungr

example (spec : BoundarySpec)
    (hostFn : HostState → RuntimePayload → HostState × Nat)
    (st st' : HostState) (p : RuntimePayload) (outVal : Nat)
    (capBudget : CapGrade) (t : EffTree)
    (hacc : realGuardedStep spec hostFn st p = .accepted st' outVal)
    (hcert : certifyEffectTree capBudget t = true) :
    BoundaryCheck spec st.locked p ∧
    (realGuardedStep spec hostFn st p =
      idealStep spec hostFn st (emulateRealAttacker spec st p)) ∧
    (∀ path ops, runUngradedTrace (eraseGrades t) path = some ops →
      ∃ totalCap finalLock,
        runGradedTrace t path = some (ops, totalCap, finalLock) ∧
        CapGrade.le totalCap capBudget ∧
        finalLock.wf) :=
  compositional_security_gate spec hostFn st st' p outVal capBudget t hacc hcert

example :
    ¬ CapGrade.le (CapGrade.mul (CapGrade.mk64 0x01 3) (CapGrade.mk64 0x04 5))
                  (CapGrade.mk64 0x03 6) :=
  bug2_composed_chain_exceeds_budget

example :
    certifyEffectTree (CapGrade.mk64 0x01 5)
      (.node 10 (CapGrade.mk64 0x01 1) .empty [.leaf (CapGrade.mk64 0x08 2) .empty]) = false ∧
    certifyEffectTree (CapGrade.mk64 0x01 5)
      (.node 10 (CapGrade.mk64 0x01 1) .empty [.leaf CapGrade.one .empty]) = true :=
  bug5_residual_leaf_escalation_caught

/-! ## Non-Vacuity Inhabitation & Executable Refinement (`InhabitationAndRefinement.lean`) -/

example :
    let stepRes := realGuardedStep witnessSpec sampleHostFn witnessHostState witnessPayload
    ∃ st' outVal,
      stepRes = .accepted st' outVal ∧
      BoundaryCheck witnessSpec witnessHostState.locked witnessPayload ∧
      certifyEffectTree witnessBudget witnessTree3Step = true :=
  witness_compositional_gate_inhabited

example (spec : BoundarySpec) (locked : Bool) (payload : RuntimePayload)
    (capBudget : CapGrade) (tree : EffTree) (samplePath : List Nat)
    (hok : (evalCertificate spec locked payload capBudget tree samplePath).overallOk = true) :
    BoundaryCheck spec locked payload ∧ certifyEffectTree capBudget tree = true :=
  evalCertificate_sound spec locked payload capBudget tree samplePath hok

/-! ## Strict Exact Axiom Pinning (`⊆ {propext}`, `0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`) -/

/-- info: 'TypeConfGuard.flowLeBool_eq_true_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.flowLeBool_eq_true_iff

/-- info: 'TypeConfGuard.flowLe_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.flowLe_trans

/-- info: 'TypeConfGuard.flowLe_join_lub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.flowLe_join_lub

/-- info: 'TypeConfGuard.bug4_untrusted_cannot_flow_to_trusted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.bug4_untrusted_cannot_flow_to_trusted

/-- info: 'TypeConfGuard.secret_cannot_flow_to_public' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.secret_cannot_flow_to_public

/-- info: 'TypeConfGuard.boundaryCheckBool_eq_true_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.boundaryCheckBool_eq_true_iff

/-- info: 'TypeConfGuard.real_ideal_emulation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.real_ideal_emulation

/-- info: 'TypeConfGuard.real_trap_preserves_state' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.real_trap_preserves_state

/-- info: 'TypeConfGuard.real_accepted_implies_boundary_check' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.real_accepted_implies_boundary_check

/-- info: 'TypeConfGuard.real_ideal_trace_emulation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.real_ideal_trace_emulation

/-- info: 'TypeConfGuard.bug1a_spoofed_tag_traps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.bug1a_spoofed_tag_traps

/-- info: 'TypeConfGuard.bug1b_reentrant_locked_traps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.bug1b_reentrant_locked_traps

/-- info: 'TypeConfGuard.CapGrade.leBool_eq_true_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.CapGrade.leBool_eq_true_iff

/-- info: 'TypeConfGuard.CapGrade.mul_assoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.CapGrade.mul_assoc

/-- info: 'TypeConfGuard.CapGrade.mul_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.CapGrade.mul_mono

/-- info: 'TypeConfGuard.CapGrade.join_lub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.CapGrade.join_lub

/-- info: 'TypeConfGuard.LockGrade.seq_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.LockGrade.seq_mono

/-- info: 'TypeConfGuard.LockGrade.lock_strict_trans_no_cycle' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.LockGrade.lock_strict_trans_no_cycle

/-- info: 'TypeConfGuard.LockGrade.lock_composed_chain_no_cycle' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.LockGrade.lock_composed_chain_no_cycle

/-- info: 'TypeConfGuard.LockGrade.bug3_lock_inversion_rejected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.LockGrade.bug3_lock_inversion_rejected

/-- info: 'TypeConfGuard.graded_tree_trace_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.graded_tree_trace_sound

/-- info: 'TypeConfGuard.grade_erasure_step_commutes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.grade_erasure_step_commutes

/-- info: 'TypeConfGuard.ungraded_runtime_sound_via_erasure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.ungraded_runtime_sound_via_erasure

/-- info: 'TypeConfGuard.compositional_security_gate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.compositional_security_gate

/-- info: 'TypeConfGuard.bug2_composed_chain_exceeds_budget' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.bug2_composed_chain_exceeds_budget

/-- info: 'TypeConfGuard.bug5_residual_leaf_escalation_caught' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.bug5_residual_leaf_escalation_caught

/-- info: 'TypeConfGuard.witness_compositional_gate_inhabited' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.witness_compositional_gate_inhabited

/-- info: 'TypeConfGuard.evalCertificate_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TypeConfGuard.evalCertificate_sound

end TypeConfGuard.Challenge
