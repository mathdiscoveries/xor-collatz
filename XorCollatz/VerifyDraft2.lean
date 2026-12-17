/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XorCollatz.PaperDraft2

/-!
# Complete Unified Pure-Kernel Axiom Verification Audit for `XorCollatz`

Prints the Lean 4 kernel axioms used by the 278 explicitly queried public theorems
and lemmas in `XorCollatz` (excluding compiler-generated auxiliary theorems such as
`*.eq_1` and unqueried definitions). A clean audit must show ONLY Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) — NEVER `sorryAx`,
`Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom.
-/

-- Defs.lean (43 public theorems)
#print axioms XorCollatz.bitLen_zero
#print axioms XorCollatz.bitLen_of_pos
#print axioms XorCollatz.bitLen_pos
#print axioms XorCollatz.bitLen_one
#print axioms XorCollatz.bitLen_three
#print axioms XorCollatz.two_pow_pred_bitLen_le
#print axioms XorCollatz.lt_two_pow_bitLen
#print axioms XorCollatz.bitLen_eq_iff
#print axioms XorCollatz.bitLen_le_iff
#print axioms XorCollatz.le_bitLen_iff
#print axioms XorCollatz.bitLen_mono
#print axioms XorCollatz.lt_of_bitLen_lt
#print axioms XorCollatz.bitLen_div_two
#print axioms XorCollatz.bitLen_two_mul
#print axioms XorCollatz.bitLen_pow_two
#print axioms XorCollatz.testBit_top_of_bitLen
#print axioms XorCollatz.testBit_eq_false_of_ge_bitLen
#print axioms XorCollatz.testBit_lt_of_eq_true
#print axioms XorCollatz.two_pow_le_of_testBit
#print axioms XorCollatz.h_even_of_odd
#print axioms XorCollatz.T_even
#print axioms XorCollatz.T_odd
#print axioms XorCollatz.S_even
#print axioms XorCollatz.S_odd
#print axioms XorCollatz.S_eq_T_of_even
#print axioms XorCollatz.S_eq_T_two_of_odd
#print axioms XorCollatz.eq_of_xor_eq_zero
#print axioms XorCollatz.h_pos_of_odd
#print axioms XorCollatz.T_pos
#print axioms XorCollatz.T_iterate_pos
#print axioms XorCollatz.S_pos
#print axioms XorCollatz.S_iterate_pos
#print axioms XorCollatz.T_three
#print axioms XorCollatz.T_twelve
#print axioms XorCollatz.T_six
#print axioms XorCollatz.T_cycle_three
#print axioms XorCollatz.isCycle_three
#print axioms XorCollatz.S_three
#print axioms XorCollatz.S_six
#print axioms XorCollatz.S_cycle_three
#print axioms XorCollatz.isShortcutCycle_three
#print axioms XorCollatz.reachesThree_iff_reachesLoop
#print axioms XorCollatz.T_iterate_inTrivialLoop

-- ParityAndCarry.lean (38 public theorems)
#print axioms XorCollatz.testBit_bitDiff
#print axioms XorCollatz.xor_div_two
#print axioms XorCollatz.and_div_two
#print axioms XorCollatz.xor_mod_two
#print axioms XorCollatz.and_mod_two
#print axioms XorCollatz.add_eq_xor_add_two_mul_and
#print axioms XorCollatz.xor_add_eq_add_two_mul_bitDiff
#print axioms XorCollatz.xor_eq_sub_add_two_mul_bitDiff
#print axioms XorCollatz.and_add_bitDiff
#print axioms XorCollatz.bitDiff_eq_sub_and
#print axioms XorCollatz.add_bitDiff_eq_or
#print axioms XorCollatz.bitDiff_eq_or_sub
#print axioms XorCollatz.bitDiff_le_left
#print axioms XorCollatz.h_carry_identity
#print axioms XorCollatz.h_carry_identity_sub_and
#print axioms XorCollatz.h_upper_bound
#print axioms XorCollatz.v2_zero
#print axioms XorCollatz.v2_of_odd
#print axioms XorCollatz.v2_of_even
#print axioms XorCollatz.exists_odd_mul_two_pow_v2
#print axioms XorCollatz.v2_succ_pos_of_odd
#print axioms XorCollatz.testBit_bitDiff_v2_of_odd
#print axioms XorCollatz.h_lower_bound_v2
#print axioms XorCollatz.h_lower_bound
#print axioms XorCollatz.h_bounds
#print axioms XorCollatz.xor_mod_two_pow
#print axioms XorCollatz.div_two_mod_two_pow
#print axioms XorCollatz.S_mod_congr
#print axioms XorCollatz.S_iterate_mod_congr
#print axioms XorCollatz.parityVec_mod_eq
#print axioms XorCollatz.testBit_add_two_pow_of_lt
#print axioms XorCollatz.testBit_add_two_pow_self
#print axioms XorCollatz.S_add_pow_two_mod
#print axioms XorCollatz.parityVec_inj_mod
#print axioms XorCollatz.parityVec_bijective_fin
#print axioms XorCollatz.parityVecZMod_natCast
#print axioms XorCollatz.parityVec_bijective_zmod
#print axioms XorCollatz.theorem1_parity_and_carry

-- Walk11Regime.lean (33 public theorems)
#print axioms XorCollatz.lt_two_pow_of_testBit_eq_false
#print axioms XorCollatz.xor_in11Regime_of_bounds
#print axioms XorCollatz.in11Regime_bitLen_ge_two
#print axioms XorCollatz.in11Regime_iff_top_bits
#print axioms XorCollatz.in11Regime_and_bitLen_T_even
#print axioms XorCollatz.in11Regime_and_bitLen_T_odd
#print axioms XorCollatz.in11Regime_T
#print axioms XorCollatz.bitLen_T_odd_of_in11
#print axioms XorCollatz.bitLen_T_even_of_in11
#print axioms XorCollatz.in11Regime_T_iterate
#print axioms XorCollatz.in11Regime_S
#print axioms XorCollatz.bitLen_S_odd_of_in11
#print axioms XorCollatz.bitLen_S_even_of_in11
#print axioms XorCollatz.in11Regime_S_iterate
#print axioms XorCollatz.outside_11Regime_progress
#print axioms XorCollatz.universal_entry_11Regime
#print axioms XorCollatz.oddSteps_le
#print axioms XorCollatz.oddSteps_add_evenSteps
#print axioms XorCollatz.bitLen_walk_in11
#print axioms XorCollatz.bitLen_walk_drift_rat
#print axioms XorCollatz.fair_coin_drift_zero
#print axioms XorCollatz.T_iterate_mul_eq_self
#print axioms XorCollatz.cycle_in_11Regime
#print axioms XorCollatz.cycle_even_eq_two_odd
#print axioms XorCollatz.cycle_period_eq_three_odd
#print axioms XorCollatz.shortcutOddSteps_le
#print axioms XorCollatz.shortcutOddSteps_add_even
#print axioms XorCollatz.S_iterate_eq_T_iterate
#print axioms XorCollatz.bitLen_S_walk_in11
#print axioms XorCollatz.shortcutCycle_balanced
#print axioms XorCollatz.exists_odd_index_of_oddSteps_pos
#print axioms XorCollatz.exists_shortcutCycle_of_cycle
#print axioms XorCollatz.theorem2_walk_11_regime

-- Mersenne.lean (6 public theorems)
#print axioms XorCollatz.h_mersenne
#print axioms XorCollatz.T_mersenne
#print axioms XorCollatz.T_iterate_three_mul_pow_two
#print axioms XorCollatz.mersenne_reaches_three
#print axioms XorCollatz.mersenne_orbit_before_three
#print axioms XorCollatz.proposition3_mersenne_collapse

-- Alternating.lean (47 public theorems)
#print axioms XorCollatz.xor_lt_two_pow
#print axioms XorCollatz.testBit_add_mul_two_pow_lt
#print axioms XorCollatz.testBit_add_mul_two_pow_ge
#print axioms XorCollatz.xor_add_mul_two_pow
#print axioms XorCollatz.two_mul_xor_two_mul
#print axioms XorCollatz.two_mul_xor_one
#print axioms XorCollatz.A_zero
#print axioms XorCollatz.A_one
#print axioms XorCollatz.A_two
#print axioms XorCollatz.three_dvd_four_pow_sub_one
#print axioms XorCollatz.three_mul_A_add_one
#print axioms XorCollatz.A_succ
#print axioms XorCollatz.A_odd
#print axioms XorCollatz.two_mul_A_lt_four_pow
#print axioms XorCollatz.A_pos
#print axioms XorCollatz.four_pow_eq_two_pow
#print axioms XorCollatz.bitLen_A
#print axioms XorCollatz.tail_strip
#print axioms XorCollatz.eval16_eq_sum_range
#print axioms XorCollatz.eval16_zero
#print axioms XorCollatz.eval16_C
#print axioms XorCollatz.eval16_one
#print axioms XorCollatz.eval16_C_add_X_mul
#print axioms XorCollatz.eval16_X_pow
#print axioms XorCollatz.coeff_shiftPoly
#print axioms XorCollatz.C_add_X_mul_shiftPoly
#print axioms XorCollatz.natDegree_shiftPoly_lt
#print axioms XorCollatz.Gstep_one
#print axioms XorCollatz.Gstep_Phi
#print axioms XorCollatz.g_h_Phi
#print axioms XorCollatz.D_zero
#print axioms XorCollatz.two_mul_poly_eq_zero
#print axioms XorCollatz.X_mul_D
#print axioms XorCollatz.alternating_invariant
#print axioms XorCollatz.alternating_at_4k
#print axioms XorCollatz.alternating_at_4k_sub_one
#print axioms XorCollatz.X_add_one_pow_two_pow
#print axioms XorCollatz.D_two_pow
#print axioms XorCollatz.Phi_D_two_pow
#print axioms XorCollatz.alternating_two_pow_peak_and_three
#print axioms XorCollatz.alternating_step1_in11
#print axioms XorCollatz.alternating_bitLen_climb
#print axioms XorCollatz.alternating_two_pow_strict_peak_and_first_hit
#print axioms XorCollatz.alternating_peak_ratio_eq
#print axioms XorCollatz.alternating_peak_ratio_tendsto
#print axioms XorCollatz.alternating_j0_exception
#print axioms XorCollatz.theorem4_alternating

-- Swapped.lean (28 public theorems)
#print axioms XorCollatz.Ttilde_even
#print axioms XorCollatz.Ttilde_odd
#print axioms XorCollatz.Stilde_odd
#print axioms XorCollatz.Ttilde_pos
#print axioms XorCollatz.Ttilde_iterate_pos
#print axioms XorCollatz.xor_two_mul_odd_of_odd
#print axioms XorCollatz.Ttilde_even_of_odd
#print axioms XorCollatz.Ttilde_two_of_odd
#print axioms XorCollatz.Ttilde_one
#print axioms XorCollatz.Ttilde_four
#print axioms XorCollatz.Ttilde_two
#print axioms XorCollatz.Ttilde_three
#print axioms XorCollatz.Ttilde_six
#print axioms XorCollatz.Ttilde_iterate_loop1
#print axioms XorCollatz.Ttilde_iterate_loop3
#print axioms XorCollatz.Ttilde_iterate_pow_two
#print axioms XorCollatz.Ttilde_iterate_pow_two_odd_eq_one
#print axioms XorCollatz.Ttilde_odd_bounds
#print axioms XorCollatz.Ttilde_odd_dichotomy
#print axioms XorCollatz.swapped_odd_bitLen_bound
#print axioms XorCollatz.swapped_odd_bitLen_nonincreasing
#print axioms XorCollatz.testBit_two_mul_succ
#print axioms XorCollatz.mod_four_eq_three_of_Stilde_odd
#print axioms XorCollatz.Stilde_testBit_of_mod_four
#print axioms XorCollatz.swapped_strict_bitLen_drop
#print axioms XorCollatz.swapped_reaches_one_or_three
#print axioms XorCollatz.swapped_cycle_classification
#print axioms XorCollatz.theorem5_swapped

-- CycleExclusion.lean (43 public theorems)
#print axioms XorCollatz.mod_two_pow_succ
#print axioms XorCollatz.full_adder_arith
#print axioms XorCollatz.add3_mod_invariant
#print axioms XorCollatz.testBit_three_mul_add_one
#print axioms XorCollatz.testBit_h
#print axioms XorCollatz.add3Carry_one
#print axioms XorCollatz.add3Carry_succ_succ
#print axioms XorCollatz.testBit_succ_eq_xor_S
#print axioms XorCollatz.add3Carry_eq_false_of_lt
#print axioms XorCollatz.packBits_lt
#print axioms XorCollatz.testBit_packBits
#print axioms XorCollatz.packBits_eq_zero_iff
#print axioms XorCollatz.popcountBits_packBits
#print axioms XorCollatz.testBit_rotR
#print axioms XorCollatz.stepCol_zero
#print axioms XorCollatz.stepCol_iterate_zero
#print axioms XorCollatz.cyclePat_lt
#print axioms XorCollatz.popcountBits_cyclePat
#print axioms XorCollatz.cycleCol_zero
#print axioms XorCollatz.stepCol_cycleCol
#print axioms XorCollatz.stepCol_iterate_cycleCol
#print axioms XorCollatz.cycle_reaches_zero_col
#print axioms XorCollatz.cyclePat_shift
#print axioms XorCollatz.stepCol_never_zero_of_loop
#print axioms XorCollatz.eq_reconstruct_of_zero_col
#print axioms XorCollatz.stepColNonzero_sound
#print axioms XorCollatz.runColPow2_sound
#print axioms XorCollatz.runColAux_sound
#print axioms XorCollatz.checkWitness_sound
#print axioms XorCollatz.minRotGo_spec
#print axioms XorCollatz.minRot_spec
#print axioms XorCollatz.checkBalancedPow2_sound
#print axioms XorCollatz.reconstruct3_eq_packBits
#print axioms XorCollatz.S_iterate_in_three_six
#print axioms XorCollatz.checkLevel_sound
#print axioms XorCollatz.level2_ok
#print axioms XorCollatz.level4_ok
#print axioms XorCollatz.level6_ok
#print axioms XorCollatz.level8_ok
#print axioms XorCollatz.level10_ok
#print axioms XorCollatz.level12_ok
#print axioms XorCollatz.no_nontrivial_shortcut_cycle_le_12
#print axioms XorCollatz.no_nontrivial_cycle_le_18

-- Examples.lean (34 public theorems)
#print axioms XorCollatz.example_25
#print axioms XorCollatz.table1_odd_steps
#print axioms XorCollatz.orbit5_values
#print axioms XorCollatz.orbit5_summary
#print axioms XorCollatz.section1_python_box
#print axioms XorCollatz.oddSteps_add
#print axioms XorCollatz.stepTrack_eq
#print axioms XorCollatz.runTrackPow2_eq
#print axioms XorCollatz.runTrackAux_eq
#print axioms XorCollatz.runTrack_eq
#print axioms XorCollatz.benchmark_179477
#print axioms XorCollatz.benchmark_87381
#print axioms XorCollatz.benchmark_764837
#print axioms XorCollatz.mutation1_no_carries_trivial
#print axioms XorCollatz.mutation2_alternating_k1_exception
#print axioms XorCollatz.mutation3_outside_11Regime_fails_walk
#print axioms XorCollatz.mutation4_swapped_two_disjoint_loops
#print axioms XorCollatz.descendStep_inv
#print axioms XorCollatz.descendPow2_inv
#print axioms XorCollatz.descendPow2_sound
#print axioms XorCollatz.checkOddPow2_sound
#print axioms XorCollatz.odd_descent_block_0
#print axioms XorCollatz.odd_descent_block_1
#print axioms XorCollatz.odd_descent_block_2
#print axioms XorCollatz.odd_descent_block_3
#print axioms XorCollatz.odd_descent_block_4
#print axioms XorCollatz.odd_descent_block_5
#print axioms XorCollatz.odd_descent_block_6
#print axioms XorCollatz.odd_descent_block_7
#print axioms XorCollatz.odd_descent_block_8
#print axioms XorCollatz.odd_descent_block_9
#print axioms XorCollatz.odd_descent_le_10000
#print axioms XorCollatz.all_reach_three_le_10000
#print axioms XorCollatz.all_reach_three_le_1000

-- PaperDraft2.lean (6 public headline theorems)
#print axioms XorCollatz.paper_thm1_parity_and_carry
#print axioms XorCollatz.paper_thm2_walk_11_regime
#print axioms XorCollatz.paper_prop3_mersenne_collapse
#print axioms XorCollatz.paper_thm4_alternating
#print axioms XorCollatz.paper_thm5_swapped
#print axioms XorCollatz.paper_prop6_kernel_verification
