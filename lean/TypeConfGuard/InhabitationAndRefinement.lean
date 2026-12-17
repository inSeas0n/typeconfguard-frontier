import TypeConfGuard.GradedEffectTrees

/-!
# TypeConfGuard.InhabitationAndRefinement

Constructive non-vacuity inhabitation witnesses proving that the hypotheses of TC1-TC5
are jointly satisfiable by concrete non-trivial MCP/contract configurations, together
with the executable decidable certificate checker backing `EmitGoldenVectors.lean`
and 4-way semantic-fidelity refinement.

Zero Mathlib, zero `sorryAx`, zero `native_decide`, zero `bv_decide`, zero `grind`,
and strictly zero `Classical.choice`.
-/

namespace TypeConfGuard

/-! ## 1. Constructive Non-Vacuity Inhabitation Witnesses -/

/-- Sample deterministic host transition incrementing `stepCount` and mixing `payloadValue`. -/
def sampleHostFn (st : HostState) (p : RuntimePayload) : HostState × Nat :=
  ({ stateHash := st.stateHash + p.payloadValue, locked := st.locked, stepCount := st.stepCount + 1 },
   p.payloadValue + 1)

def witnessSpec : BoundarySpec :=
  { expectedTag := 1, sinkLabel := ⟨.low, .trusted⟩, forbidReentrant := true }

def witnessHostState : HostState :=
  { stateHash := 4660, locked := true, stepCount := 0 }

def witnessPayload : RuntimePayload :=
  { actualTag := 1, payloadLabel := ⟨.low, .trusted⟩, isReentrant := false, payloadValue := 77 }

/-- Non-vacuity witness 1: Concrete `IdealInput` is constructively inhabited. -/
def witnessIdealInput : IdealInput witnessSpec witnessHostState.locked :=
  ⟨witnessPayload, (boundaryCheckBool_eq_true_iff witnessSpec witnessHostState.locked witnessPayload).mp rfl⟩

/-- Concrete 3-step flexibly graded effect tree with non-empty residual leaf `(0x02, 2)`
and strictly ascending lock chain `[1,1] -> [2,3] -> [4,5]` + residual `[6,6]`. -/
def witnessBudget : CapGrade := CapGrade.mk64 0x07 10

def witnessTree3Step : EffTree :=
  .node 101 (CapGrade.mk64 0x01 2) (.span 1 1) [
    .node 102 (CapGrade.mk64 0x02 3) (.span 2 3) [
      .node 103 (CapGrade.mk64 0x04 3) (.span 4 5) [
        .leaf (CapGrade.mk64 0x02 2) (.span 6 6)
      ]
    ],
    .node 104 (CapGrade.mk64 0x01 1) (.span 2 2) [
      .leaf (CapGrade.mk64 0x04 4) (.span 5 7)
    ]
  ]

theorem witness_tree_certified : certifyEffectTree witnessBudget witnessTree3Step = true := rfl

theorem witness_tree_summary_exact :
    treeCapSummary witnessTree3Step = CapGrade.mk64 0x07 10 := rfl

/-- Non-vacuity witness 2: Concrete execution trace on `witnessTree3Step` saturates budget
with non-empty residual leaf and strictly ascending lock chain `[1, 6]`. -/
theorem witness_tree_trace_branch0 :
    runGradedTrace witnessTree3Step [0, 0, 0] =
      some ([101, 102, 103], CapGrade.mk64 0x07 10, .span 1 6) := rfl

theorem witness_tree_erasure_branch0 :
    runUngradedTrace (eraseGrades witnessTree3Step) [0, 0, 0] = some [101, 102, 103] := rfl

theorem witness_tree_trace_branch1 :
    runGradedTrace witnessTree3Step [1, 0] =
      some ([101, 104], CapGrade.mk64 0x05 7, .span 1 7) := rfl

/-- Non-vacuity witness 3: Full TC5 Compositional Security Gate is concretely inhabited. -/
theorem witness_compositional_gate_inhabited :
    let stepRes := realGuardedStep witnessSpec sampleHostFn witnessHostState witnessPayload
    ∃ st' outVal,
      stepRes = .accepted st' outVal ∧
      BoundaryCheck witnessSpec witnessHostState.locked witnessPayload ∧
      certifyEffectTree witnessBudget witnessTree3Step = true :=
  ⟨{ stateHash := 4737, locked := true, stepCount := 1 }, 78,
   rfl, witnessIdealInput.admissible, witness_tree_certified⟩

/-! ## 2. Executable Decidable Certificate Checker (4-Way Refinement Oracle) -/

/-- Structured verdict emitted by the Pure-Init Lean 4.37.0 executable oracle. -/
structure CertVerdict where
  boundaryOk : Bool
  capOk : Bool
  lockOk : Bool
  treeCapMask : Nat
  treeCapCost : Nat
  erasureMatch : Bool
  overallOk : Bool
deriving DecidableEq, Repr, BEq

/-- Evaluate a complete TypeConfGuard certificate (boundary + effect tree + trace erasure). -/
def evalCertificate (spec : BoundarySpec) (locked : Bool) (payload : RuntimePayload)
    (capBudget : CapGrade) (tree : EffTree) (samplePath : List Nat) : CertVerdict :=
  let bOk := boundaryCheckBool spec locked payload
  let summary := treeCapSummary tree
  let cOk := summary.leBool capBudget
  let lOk := checkLockTree tree
  let gradedOps := optMap (fun r => r.1) (runGradedTrace tree samplePath)
  let ungradedOps := runUngradedTrace (eraseGrades tree) samplePath
  let eMatch := optNatListEqBool gradedOps ungradedOps
  {
    boundaryOk := bOk
    capOk := cOk
    lockOk := lOk
    treeCapMask := summary.mask.toNat
    treeCapCost := summary.cost
    erasureMatch := eMatch
    overallOk := bOk && cOk && lOk && eMatch
  }

/-- Soundness bridge: whenever `evalCertificate` returns `overallOk = true`,
both the runtime boundary check and the effect-tree certification provably hold. -/
theorem evalCertificate_sound (spec : BoundarySpec) (locked : Bool) (payload : RuntimePayload)
    (capBudget : CapGrade) (tree : EffTree) (samplePath : List Nat)
    (hok : (evalCertificate spec locked payload capBudget tree samplePath).overallOk = true) :
    BoundaryCheck spec locked payload ∧ certifyEffectTree capBudget tree = true := by
  unfold evalCertificate at hok
  have h1 := (bool_and_eq_true_iff _ _).mp hok
  have h2 := (bool_and_eq_true_iff _ _).mp h1.1
  have h3 := (bool_and_eq_true_iff _ _).mp h2.1
  have hb := (boundaryCheckBool_eq_true_iff spec locked payload).mp h3.1
  have hcert : certifyEffectTree capBudget tree = true :=
    (bool_and_eq_true_iff _ _).mpr ⟨h3.2, h2.2⟩
  exact ⟨hb, hcert⟩

end TypeConfGuard
