import TypeConfGuard

/-!
# TypeConfGuard.VerifyAxioms

Audits the exact kernel axiom footprint of every public theorem across all 5
Pure-Init Lean 4.37.0 modules. Required invariant:
- ZERO `sorryAx`
- ZERO `Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide` / `bv_decide`)
- ZERO `Classical.choice` across the entire constructive core
- ZERO Mathlib dependencies
-/

-- Module 1: IFCLatticeCore
#print axioms TypeConfGuard.Conf.leBool_eq_true_iff
#print axioms TypeConfGuard.Conf.le_refl
#print axioms TypeConfGuard.Conf.le_antisymm
#print axioms TypeConfGuard.Conf.le_trans
#print axioms TypeConfGuard.Conf.le_join_left
#print axioms TypeConfGuard.Conf.le_join_right
#print axioms TypeConfGuard.Conf.join_lub
#print axioms TypeConfGuard.Taint.leBool_eq_true_iff
#print axioms TypeConfGuard.Taint.le_refl
#print axioms TypeConfGuard.Taint.le_antisymm
#print axioms TypeConfGuard.Taint.le_trans
#print axioms TypeConfGuard.Taint.le_join_left
#print axioms TypeConfGuard.Taint.le_join_right
#print axioms TypeConfGuard.Taint.join_lub
#print axioms TypeConfGuard.flowLeBool_eq_true_iff
#print axioms TypeConfGuard.flowLe_refl
#print axioms TypeConfGuard.flowLe_antisymm
#print axioms TypeConfGuard.flowLe_trans
#print axioms TypeConfGuard.flowLe_join_left
#print axioms TypeConfGuard.flowLe_join_right
#print axioms TypeConfGuard.flowLe_join_lub
#print axioms TypeConfGuard.flowLe_bot
#print axioms TypeConfGuard.flowLe_top
#print axioms TypeConfGuard.bug4_untrusted_cannot_flow_to_trusted
#print axioms TypeConfGuard.secret_cannot_flow_to_public

-- Module 2: RealIdealEmulation
#print axioms TypeConfGuard.boundaryCheckBool_eq_true_iff
#print axioms TypeConfGuard.real_ideal_emulation
#print axioms TypeConfGuard.real_trap_preserves_state
#print axioms TypeConfGuard.real_accepted_implies_boundary_check
#print axioms TypeConfGuard.real_ideal_trace_emulation
#print axioms TypeConfGuard.bug1a_spoofed_tag_traps
#print axioms TypeConfGuard.bug1a_concrete_tag2_vs_tag1
#print axioms TypeConfGuard.bug1b_reentrant_locked_traps
#print axioms TypeConfGuard.bug1b_concrete_reentrant_traps
#print axioms TypeConfGuard.bug4_boundary_rejects_untrusted

-- Module 3: TypedPOMAlgebra
#print axioms TypeConfGuard.CapGrade.leBool_eq_true_iff
#print axioms TypeConfGuard.CapGrade.le_refl
#print axioms TypeConfGuard.CapGrade.le_antisymm
#print axioms TypeConfGuard.CapGrade.le_trans
#print axioms TypeConfGuard.CapGrade.mul_one_left
#print axioms TypeConfGuard.CapGrade.mul_one_right
#print axioms TypeConfGuard.CapGrade.mul_assoc
#print axioms TypeConfGuard.CapGrade.mul_mono
#print axioms TypeConfGuard.CapGrade.le_mul_left
#print axioms TypeConfGuard.CapGrade.le_mul_right
#print axioms TypeConfGuard.CapGrade.le_join_left
#print axioms TypeConfGuard.CapGrade.le_join_right
#print axioms TypeConfGuard.CapGrade.join_lub
#print axioms TypeConfGuard.LockGrade.wfBool_eq_true_iff
#print axioms TypeConfGuard.LockGrade.leBool_eq_true_iff
#print axioms TypeConfGuard.LockGrade.le_refl
#print axioms TypeConfGuard.LockGrade.le_trans
#print axioms TypeConfGuard.LockGrade.le_antisymm
#print axioms TypeConfGuard.LockGrade.seq_wf
#print axioms TypeConfGuard.LockGrade.seq_mono
#print axioms TypeConfGuard.LockGrade.lock_strict_trans_no_cycle
#print axioms TypeConfGuard.LockGrade.lock_composed_chain_no_cycle
#print axioms TypeConfGuard.LockGrade.bug3_lock_inversion_rejected
#print axioms TypeConfGuard.LockGrade.lock_cycle_3_rejected

-- Module 4: GradedEffectTrees
#print axioms TypeConfGuard.le_treeCapSummaryList_of_listGet?
#print axioms TypeConfGuard.eraseGradesList_listGet?
#print axioms TypeConfGuard.checkLockTreeList_of_listGet?
#print axioms TypeConfGuard.grade_erasure_step_commutes
#print axioms TypeConfGuard.graded_trace_bounded_aux
#print axioms TypeConfGuard.graded_tree_trace_sound
#print axioms TypeConfGuard.grade_erasure_trace_commutes_aux
#print axioms TypeConfGuard.ungraded_runtime_sound_via_erasure
#print axioms TypeConfGuard.compositional_security_gate
#print axioms TypeConfGuard.bug2_composed_chain_exceeds_budget
#print axioms TypeConfGuard.bug2_effect_tree_rejected
#print axioms TypeConfGuard.bug5_residual_leaf_escalation_caught

-- Module 5: InhabitationAndRefinement
#print axioms TypeConfGuard.witness_tree_certified
#print axioms TypeConfGuard.witness_tree_summary_exact
#print axioms TypeConfGuard.witness_tree_trace_branch0
#print axioms TypeConfGuard.witness_tree_erasure_branch0
#print axioms TypeConfGuard.witness_tree_trace_branch1
#print axioms TypeConfGuard.witness_compositional_gate_inhabited
#print axioms TypeConfGuard.evalCertificate_sound
