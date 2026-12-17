import TypeConfGuard.RealIdealEmulation
import TypeConfGuard.TypedPOMAlgebra

/-!
# TypeConfGuard.GradedEffectTrees

Constructive Pure-Init Lean 4.37.0 formalization of Flexibly Graded Effect Trees
(`arXiv:2612.04709`) unified with Real-Ideal Type-Confusion Emulation (`arXiv:2611.20298`):
- Inductive `EffTree` carrying operation grades and residual continuation leaf grades.
- Bottom-up `treeCapSummary` and top-down `checkLockTree` static certifiers.
- Theorem TC4a: Every root-to-leaf trace (including residual leaf grades) is bounded by
  the certified tree grade and respects strict ascending deadlock-free lock order.
- Theorem TC4b: Single-step and multi-step Grade-Erasure Commutation transferring static
  effect-tree bounds directly onto ungraded runtime execution.
- Theorem TC5: Compositional MCP & Smart-Contract Security Gate uniting TC1-TC4.
- Refutations of BUG2 (composed capability/cost escalation) and BUG5 (residual leaf omission).

Zero Mathlib, zero `sorryAx`, zero `native_decide`, zero `bv_decide`, zero `grind`,
and strictly zero `Classical.choice`.
-/

namespace TypeConfGuard

/-- Pure constructive list indexing (0 axioms). -/
def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet? xs n

/-- Pure constructive `Option.map` (0 axioms). -/
def optMap {α β : Type} (f : α → β) : Option α → Option β
  | none => none
  | some a => some (f a)

/-- Pure constructive `List Nat` equality boolean check (0 axioms). -/
def natListEqBool : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => natEqBool x y && natListEqBool xs ys
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- Pure constructive `Option (List Nat)` equality boolean check (0 axioms). -/
def optNatListEqBool : Option (List Nat) → Option (List Nat) → Bool
  | none, none => true
  | some xs, some ys => natListEqBool xs ys
  | none, some _ => false
  | some _, none => false

/-- Flexibly graded effect tree: leaves carry residual continuation grades;
internal nodes carry executed operation IDs, capability/cost grades, and lock grades. -/
inductive EffTree where
  | leaf (residual : CapGrade) (lockResidual : LockGrade)
  | node (opId : Nat) (opGrade : CapGrade) (opLock : LockGrade) (children : List EffTree)
deriving Repr, BEq

/-- Ungraded runtime effect tree obtained after erasing all static POM grades. -/
inductive UngradedTree where
  | leaf
  | node (opId : Nat) (children : List UngradedTree)
deriving Repr, BEq

mutual
/-- Exact bottom-up capability/cost upper bound of an `EffTree` across all traces. -/
def treeCapSummary : EffTree → CapGrade
  | .leaf residual _ => residual
  | .node _ opGrade _ children => CapGrade.mul opGrade (treeCapSummaryList children)

/-- Least upper bound across sibling continuation branches. -/
def treeCapSummaryList : List EffTree → CapGrade
  | [] => CapGrade.one
  | c :: cs => CapGrade.join (treeCapSummary c) (treeCapSummaryList cs)
end

mutual
/-- Erase all static `CapGrade` and `LockGrade` annotations from an `EffTree`. -/
def eraseGrades : EffTree → UngradedTree
  | .leaf _ _ => .leaf
  | .node opId _ _ children => .node opId (eraseGradesList children)

def eraseGradesList : List EffTree → List UngradedTree
  | [] => []
  | c :: cs => eraseGrades c :: eraseGradesList cs
end

mutual
/-- Static lock-order checker ensuring every root-to-leaf path (including residual locks)
composes strictly ascending under `LockGrade.seq?`. -/
def checkLockTreeAux (prefixLock : LockGrade) : EffTree → Bool
  | .leaf _ lockResidual =>
    match LockGrade.seq? prefixLock lockResidual with
    | some _ => true
    | none => false
  | .node _ _ opLock children =>
    match LockGrade.seq? prefixLock opLock with
    | none => false
    | some nextLock => checkLockTreeList nextLock children

def checkLockTreeList (prefixLock : LockGrade) : List EffTree → Bool
  | [] => true
  | c :: cs => checkLockTreeAux prefixLock c && checkLockTreeList prefixLock cs
end

/-- Top-level lock-order certification starting from empty held lock set. -/
def checkLockTree (t : EffTree) : Bool :=
  checkLockTreeAux .empty t

/-- Combined static flexibly graded effect-tree certifier (capability/cost + lock-order). -/
def certifyEffectTree (capBudget : CapGrade) (t : EffTree) : Bool :=
  (treeCapSummary t).leBool capBudget && checkLockTree t

/-! ## Helper List Lemmas -/

theorem le_treeCapSummaryList_of_listGet? :
    ∀ (cs : List EffTree) (idx : Nat) (c : EffTree),
      listGet? cs idx = some c → CapGrade.le (treeCapSummary c) (treeCapSummaryList cs)
  | [], _, _, h => by cases h
  | x :: xs, 0, c, h => by
    cases h
    exact CapGrade.le_join_left (treeCapSummary x) (treeCapSummaryList xs)
  | x :: xs, idx + 1, c, h =>
    CapGrade.le_trans
      (le_treeCapSummaryList_of_listGet? xs idx c h)
      (CapGrade.le_join_right (treeCapSummary x) (treeCapSummaryList xs))

theorem eraseGradesList_listGet? :
    ∀ (cs : List EffTree) (idx : Nat),
      listGet? (eraseGradesList cs) idx = optMap eraseGrades (listGet? cs idx)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, idx + 1 => eraseGradesList_listGet? xs idx

theorem checkLockTreeList_of_listGet? :
    ∀ (prefixLock : LockGrade) (cs : List EffTree) (idx : Nat) (c : EffTree),
      checkLockTreeList prefixLock cs = true →
      listGet? cs idx = some c →
      checkLockTreeAux prefixLock c = true
  | _, [], _, _, _, h => by cases h
  | prefixLock, _ :: xs, 0, c, hchk, hget => by
    cases hget
    exact ((bool_and_eq_true_iff _ _).mp hchk).1
  | prefixLock, _ :: xs, idx + 1, c, hchk, hget =>
    checkLockTreeList_of_listGet? prefixLock xs idx c ((bool_and_eq_true_iff _ _).mp hchk).2 hget

/-! ## Small-Step Operational Semantics & Grade Erasure (`TC4b`) -/

/-- Single small step on a graded `EffTree` choosing continuation branch `idx`. -/
def gradedStep (t : EffTree) (idx : Nat) : Option (Nat × CapGrade × LockGrade × EffTree) :=
  match t with
  | .leaf _ _ => none
  | .node opId opGrade opLock children =>
    match listGet? children idx with
    | none => none
    | some child => some (opId, opGrade, opLock, child)

/-- Single small step on an ungraded `UngradedTree` choosing continuation branch `idx`. -/
def ungradedStep (u : UngradedTree) (idx : Nat) : Option (Nat × UngradedTree) :=
  match u with
  | .leaf => none
  | .node opId children =>
    match listGet? children idx with
    | none => none
    | some child => some (opId, child)

/-- TC4b (Single-Step Grade-Erasure Commutation):
Taking a graded small step and erasing grades commutes identically with erasing grades
and taking an ungraded runtime small step. -/
theorem grade_erasure_step_commutes (t : EffTree) (idx : Nat) :
    optMap (fun (opId, _, _, child) => (opId, eraseGrades child)) (gradedStep t idx) =
      ungradedStep (eraseGrades t) idx := by
  cases t with
  | leaf _ _ => rfl
  | node opId opGrade opLock children =>
    dsimp only [gradedStep, eraseGrades, ungradedStep]
    rw [eraseGradesList_listGet?]
    cases listGet? children idx <;> rfl

/-- Multi-step graded trace evaluator accumulating executed ops, total `CapGrade`
(including residual leaf grade), and composed `LockGrade`. -/
def runGradedTraceAux (accLock : LockGrade) :
    EffTree → List Nat → Option (List Nat × CapGrade × LockGrade)
  | .leaf residual lockResidual, [] =>
    match LockGrade.seq? accLock lockResidual with
    | some finalLock => some ([], residual, finalLock)
    | none => none
  | .leaf _ _, _ :: _ => none
  | .node _ _ _ _, [] => none
  | .node opId opGrade opLock children, idx :: rest =>
    match LockGrade.seq? accLock opLock with
    | none => none
    | some nextLock =>
      match listGet? children idx with
      | none => none
      | some child =>
        match runGradedTraceAux nextLock child rest with
        | none => none
        | some (ops, subCap, finalLock) =>
          some (opId :: ops, CapGrade.mul opGrade subCap, finalLock)

def runGradedTrace (t : EffTree) (path : List Nat) :
    Option (List Nat × CapGrade × LockGrade) :=
  runGradedTraceAux .empty t path

/-- Multi-step ungraded runtime trace evaluator operating purely on erased trees. -/
def runUngradedTrace : UngradedTree → List Nat → Option (List Nat)
  | .leaf, [] => some []
  | .leaf, _ :: _ => none
  | .node _ _, [] => none
  | .node opId children, idx :: rest =>
    match listGet? children idx with
    | none => none
    | some child =>
      match runUngradedTrace child rest with
      | none => none
      | some ops => some (opId :: ops)

/-- TC4a (Every-Trace Capability-Budget & Lock-Order Soundness):
For every finite root-to-leaf path through `t`, if `runGradedTraceAux accLock t path`
yields `(ops, totalCap, finalLock)`, then `totalCap ≤ treeCapSummary t` (including the
residual leaf grade) and `finalLock` is well-formed. -/
theorem graded_trace_bounded_aux :
    ∀ (path : List Nat) (t : EffTree) (accLock : LockGrade)
      (ops : List Nat) (totalCap : CapGrade) (finalLock : LockGrade),
      runGradedTraceAux accLock t path = some (ops, totalCap, finalLock) →
      CapGrade.le totalCap (treeCapSummary t) ∧ finalLock.wf
  | [], .leaf residual lockResidual, accLock, ops, totalCap, finalLock, h => by
    dsimp only [runGradedTraceAux] at h
    cases hseq : LockGrade.seq? accLock lockResidual with
    | none =>
      rw [hseq] at h
      cases h
    | some fl =>
      rw [hseq] at h
      cases h
      exact ⟨CapGrade.le_refl residual, LockGrade.seq_wf hseq⟩
  | _ :: _, .leaf _ _, _, _, _, _, h => by cases h
  | [], .node _ _ _ _, _, _, _, _, h => by cases h
  | idx :: rest, .node opId opGrade opLock children, accLock, ops, totalCap, finalLock, h => by
    dsimp only [runGradedTraceAux] at h
    cases hseq : LockGrade.seq? accLock opLock with
    | none =>
      rw [hseq] at h
      cases h
    | some nextLock =>
      rw [hseq] at h; dsimp only at h
      cases hget : listGet? children idx with
      | none =>
        rw [hget] at h; dsimp only at h
        cases h
      | some child =>
        rw [hget] at h; dsimp only at h
        cases hsub : runGradedTraceAux nextLock child rest with
        | none =>
          rw [hsub] at h; dsimp only at h
          cases h
        | some res =>
          rcases res with ⟨subOps, subCap, subLock⟩
          have ih := graded_trace_bounded_aux rest child nextLock subOps subCap subLock hsub
          rw [hsub] at h; dsimp only at h
          cases h
          have hchild := le_treeCapSummaryList_of_listGet? children idx child hget
          have hsubLe := CapGrade.le_trans ih.1 hchild
          exact ⟨CapGrade.mul_mono (CapGrade.le_refl opGrade) hsubLe, ih.2⟩

/-- TC4a (Certified Tree Bounds Every Trace Against Root Budget):
If `certifyEffectTree capBudget t = true`, every finite root-to-leaf graded trace
satisfies `totalCap ≤ capBudget` and `finalLock.wf`. -/
theorem graded_tree_trace_sound (capBudget : CapGrade) (t : EffTree) (path : List Nat)
    (ops : List Nat) (totalCap : CapGrade) (finalLock : LockGrade)
    (hcert : certifyEffectTree capBudget t = true)
    (hrun : runGradedTrace t path = some (ops, totalCap, finalLock)) :
    CapGrade.le totalCap capBudget ∧ finalLock.wf := by
  have hc := (bool_and_eq_true_iff _ _).mp hcert
  have hsum : CapGrade.le (treeCapSummary t) capBudget :=
    (CapGrade.leBool_eq_true_iff _ _).mp hc.1
  have htr := graded_trace_bounded_aux path t .empty ops totalCap finalLock hrun
  exact ⟨CapGrade.le_trans htr.1 hsum, htr.2⟩

/-- TC4b (Multi-Step Grade-Erasure Commutation on Lock-Certified Trees):
When `checkLockTreeAux accLock t = true`, executing the graded tree and projecting ops
is bit-for-bit identical to executing the ungraded erased tree `eraseGrades t`. -/
theorem grade_erasure_trace_commutes_aux :
    ∀ (path : List Nat) (t : EffTree) (accLock : LockGrade),
      checkLockTreeAux accLock t = true →
      optMap (fun r => r.1) (runGradedTraceAux accLock t path) =
        runUngradedTrace (eraseGrades t) path
  | [], .leaf residual lockResidual, accLock, hchk => by
    dsimp only [checkLockTreeAux] at hchk
    dsimp only [runGradedTraceAux, eraseGrades, runUngradedTrace]
    cases hseq : LockGrade.seq? accLock lockResidual with
    | none =>
      rw [hseq] at hchk
      cases hchk
    | some _ => rfl
  | _ :: _, .leaf _ _, _, _ => rfl
  | [], .node _ _ _ _, _, _ => rfl
  | idx :: rest, .node opId opGrade opLock children, accLock, hchk => by
    dsimp only [checkLockTreeAux] at hchk
    dsimp only [runGradedTraceAux, eraseGrades, runUngradedTrace]
    rw [eraseGradesList_listGet?]
    cases hseq : LockGrade.seq? accLock opLock with
    | none =>
      rw [hseq] at hchk
      cases hchk
    | some nextLock =>
      rw [hseq] at hchk; dsimp only at hchk
      cases hget : listGet? children idx with
      | none => rfl
      | some child =>
        have hchildChk := checkLockTreeList_of_listGet? nextLock children idx child hchk hget
        have ih := grade_erasure_trace_commutes_aux rest child nextLock hchildChk
        dsimp only [optMap]
        cases hsub : runGradedTraceAux nextLock child rest with
        | none =>
          rw [hsub] at ih
          dsimp only [optMap] at ih
          rw [← ih]
        | some res =>
          rcases res with ⟨subOps, subCap, subLock⟩
          rw [hsub] at ih
          dsimp only [optMap] at ih
          rw [← ih]

/-- TC4b (Ungraded Runtime Soundness via Grade Erasure):
Every ungraded runtime execution trace `runUngradedTrace (eraseGrades t) path = some ops`
of a certified `EffTree` lifts to a matching graded execution whose capability/cost
(including residual leaf) is bounded by `capBudget` and whose lock chain is deadlock-free. -/
theorem ungraded_runtime_sound_via_erasure (capBudget : CapGrade) (t : EffTree)
    (path : List Nat) (ops : List Nat)
    (hcert : certifyEffectTree capBudget t = true)
    (hungr : runUngradedTrace (eraseGrades t) path = some ops) :
    ∃ totalCap finalLock,
      runGradedTrace t path = some (ops, totalCap, finalLock) ∧
      CapGrade.le totalCap capBudget ∧
      finalLock.wf := by
  have hlock : checkLockTreeAux .empty t = true :=
    ((bool_and_eq_true_iff _ _).mp hcert).2
  have hcomm := grade_erasure_trace_commutes_aux path t .empty hlock
  rw [hungr] at hcomm
  cases hrun : runGradedTraceAux .empty t path with
  | none =>
    rw [hrun] at hcomm
    cases hcomm
  | some res =>
    rcases res with ⟨gOps, totalCap, finalLock⟩
    rw [hrun] at hcomm
    cases hcomm
    have hsound := graded_tree_trace_sound capBudget t path gOps totalCap finalLock hcert hrun
    exact ⟨totalCap, finalLock, hrun, hsound.1, hsound.2⟩

/-! ## Compositional MCP & Smart-Contract Security Gate (`TC5`) -/

/-- TC5 (Compositional MCP & Smart-Contract Security Gate):
Any non-trapped guarded boundary call paired with a certified flexibly graded effect tree
guarantees BOTH:
(1) Real-Ideal type-confusion security (the payload satisfies `BoundaryCheck` and is
    emulated identically by `IdealAction.submit`), AND
(2) Every ungraded runtime execution trace of `eraseGrades t` adheres to `capBudget`
    (including residual leaf continuations) and strict ascending deadlock-free lock order. -/
theorem compositional_security_gate (spec : BoundarySpec)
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
        finalLock.wf) := by
  refine ⟨real_accepted_implies_boundary_check spec hostFn st st' p outVal hacc,
          real_ideal_emulation spec hostFn st p, ?_⟩
  intro path ops hungr
  exact ungraded_runtime_sound_via_erasure capBudget t path ops hcert hungr

/-! ## Explicit Refutations of `BUG2` and `BUG5` -/

/-- BUG2 Refutation: Composed MCP tool chain `READ(0x01, cost 3) · EXEC(0x04, cost 5)`
exceeds policy budget `READ|WRITE(0x03, cost 6)` in both capability mask and cost. -/
theorem bug2_composed_chain_exceeds_budget :
    ¬ CapGrade.le (CapGrade.mul (CapGrade.mk64 0x01 3) (CapGrade.mk64 0x04 5))
                  (CapGrade.mk64 0x03 6) := by
  intro h
  have hbool : CapGrade.leBool (CapGrade.mul (CapGrade.mk64 0x01 3) (CapGrade.mk64 0x04 5))
                 (CapGrade.mk64 0x03 6) = true :=
    (CapGrade.leBool_eq_true_iff _ _).mpr h
  cases hbool

/-- BUG2 Effect-Tree Refutation: Multi-step tree containing `READ(3) -> EXEC(5)` fails cert. -/
theorem bug2_effect_tree_rejected :
    certifyEffectTree (CapGrade.mk64 0x03 6)
      (.node 1 (CapGrade.mk64 0x01 3) .empty
        [.node 2 (CapGrade.mk64 0x04 5) .empty [.leaf CapGrade.one .empty]]) = false := rfl

/-- BUG5 Refutation (Residual Leaf Escalation):
A tree whose internal op is benign `READ(0x01, 1)` but whose residual leaf carries
`EXEC(0x08, 2)` is properly rejected against `READ(0x01, 5)`, whereas dropping the
residual leaf (`⟨0, 0⟩`) would falsely pass. -/
theorem bug5_residual_leaf_escalation_caught :
    certifyEffectTree (CapGrade.mk64 0x01 5)
      (.node 10 (CapGrade.mk64 0x01 1) .empty [.leaf (CapGrade.mk64 0x08 2) .empty]) = false ∧
    certifyEffectTree (CapGrade.mk64 0x01 5)
      (.node 10 (CapGrade.mk64 0x01 1) .empty [.leaf CapGrade.one .empty]) = true :=
  ⟨rfl, rfl⟩

end TypeConfGuard
