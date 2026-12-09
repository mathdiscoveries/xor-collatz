/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XorCollatz

import Mathlib.Tactic

/-!
# Sanity and Definition Calibration Suite for `XorCollatz`

Affirmative and negative definition calibration tests for every public definition
specified in `Challenge.lean` (which intentionally holds 6 `sorry` specification
placeholders per the Palomar Comparator interface). All theorems in this calibration
suite, `Solution.lean`, and the active modules imported by `XorCollatz.lean` compile with
zero `sorry`, zero warnings, and standard axioms only (the legacy sources `XorCollatz/Basic.lean`, `XorCollatz/Parity.lean`, and `XorCollatz/Walk.lean` are not imported by `XorCollatz.lean`, not built by the default targets, and not audited). All 6 compared headline theorems in `Challenge.lean`
are closed conjunctions (`0` top-level binders).
-/

@[expose] public section

namespace XorCollatzSanity

open XorCollatz Polynomial

theorem h_pos : h 3 = 12 := by decide
theorem h_neg : h 3 ≠ 10 := by decide

theorem T_pos : T 3 = 12 := by decide
theorem T_neg : T 3 ≠ 10 := by decide

theorem S_pos : S 3 = 6 := by decide
theorem S_neg : S 3 ≠ 12 := by decide

theorem bitLen_pos : bitLen 3 = 2 := by decide
theorem bitLen_neg : bitLen 3 ≠ 3 := by decide

theorem in11Regime_pos : in11Regime 3 := by decide
theorem in11Regime_neg : ¬ in11Regime 2 := by decide

theorem inTrivialLoop_pos : InTrivialLoop 12 := by decide
theorem inTrivialLoop_neg : ¬ InTrivialLoop 5 := by decide

theorem isCycle_pos : IsCycle 3 3 := isCycle_three

theorem isCycle_neg : ¬ IsCycle 3 1 := by
  rintro ⟨_, _, h1⟩
  have hv : T^[1] 3 = 12 := by decide
  rw [hv] at h1
  exact absurd h1 (by decide)

theorem isShortcutCycle_pos : IsShortcutCycle 3 2 := isShortcutCycle_three

theorem isShortcutCycle_neg : ¬ IsShortcutCycle 3 1 := by
  rintro ⟨_, _, h1⟩
  have hv : S^[1] 3 = 6 := by decide
  rw [hv] at h1
  exact absurd h1 (by decide)

theorem reachesThree_pos : ReachesThree 3 := ⟨0, rfl⟩

private theorem T_iter_zero (t : ℕ) : T^[t] 0 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    decide

theorem reachesThree_neg : ¬ ReachesThree 0 := by
  rintro ⟨t, ht⟩
  rw [T_iter_zero t] at ht
  exact absurd ht (by decide)

theorem bitDiff_pos : bitDiff 6 10 = 4 := by decide
theorem bitDiff_neg : bitDiff 6 10 ≠ 0 := by decide

theorem v2_pos : v2 12 = 2 := by
  rw [v2]; simp only [show (12 : ℕ) ≠ 0 by decide, ↓reduceDIte, show (12 : ℕ) % 2 = 0 by decide, ↓reduceIte]
  rw [v2]; simp only [show (6 : ℕ) ≠ 0 by decide, ↓reduceDIte, show (6 : ℕ) % 2 = 0 by decide, ↓reduceIte]
  rw [v2]; simp

theorem v2_neg : v2 12 ≠ 1 := by
  rw [v2_pos]
  decide

theorem parityVec_pos : parityVec 1 3 ⟨0, by decide⟩ = true := by decide
theorem parityVec_neg : parityVec 1 2 ⟨0, by decide⟩ ≠ true := by decide

theorem parityVecZMod_pos : parityVecZMod 1 (1 : ZMod (2 ^ 1)) ⟨0, by decide⟩ = true := by decide
theorem parityVecZMod_neg : parityVecZMod 1 (0 : ZMod (2 ^ 1)) ⟨0, by decide⟩ ≠ true := by decide

theorem oddSteps_pos : oddSteps 3 3 = 1 := by decide
theorem oddSteps_neg : oddSteps 3 3 ≠ 2 := by decide

theorem evenSteps_pos : evenSteps 3 3 = 2 := by decide
theorem evenSteps_neg : evenSteps 3 3 ≠ 1 := by decide

theorem shortcutOddSteps_pos : shortcutOddSteps 3 2 = 1 := by decide
theorem shortcutOddSteps_neg : shortcutOddSteps 3 2 ≠ 0 := by decide

theorem shortcutEvenSteps_pos : shortcutEvenSteps 3 2 = 1 := by decide
theorem shortcutEvenSteps_neg : shortcutEvenSteps 3 2 ≠ 0 := by decide

theorem A_pos : A 2 = 5 := by decide
theorem A_neg : A 2 ≠ 4 := by decide

theorem g_pos : g 2 = 13 := by decide
theorem g_neg : g 2 ≠ 12 := by decide

theorem eval16_pos : eval16 (0 : Polynomial (ZMod 2)) = 0 := by
  simp [eval16]

theorem eval16_neg : eval16 (1 : Polynomial (ZMod 2)) ≠ 0 := by
  simp [eval16]

theorem Phi_pos : Phi (0 : Polynomial (ZMod 2)) = 0 := by
  simp [Phi, eval16]

theorem Phi_neg : Phi (1 : Polynomial (ZMod 2)) ≠ 0 := by
  simp [Phi, eval16]

theorem D_pos : D 0 = 0 := rfl

theorem D_neg : D 1 ≠ 0 := by
  have h1 : D 1 = 1 := by
    change (X + 1) * (0 : Polynomial (ZMod 2)) + 1 = 1
    simp
  rw [h1]
  exact one_ne_zero

theorem Ttilde_pos : Ttilde 1 = 4 := by decide
theorem Ttilde_neg : Ttilde 1 ≠ 2 := by decide

theorem inSwappedLoop1_pos : InSwappedLoop1 4 := Or.inr (Or.inl rfl)

theorem inSwappedLoop1_neg : ¬ InSwappedLoop1 3 := by
  rintro (h | h | h) <;> exact absurd h (by decide)

theorem inSwappedLoop3_pos : InSwappedLoop3 6 := Or.inr rfl

theorem inSwappedLoop3_neg : ¬ InSwappedLoop3 1 := by
  rintro (h | h) <;> exact absurd h (by decide)

end XorCollatzSanity
