/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XorCollatz.Defs

import Mathlib.Tactic

/-!
# Proposition 3: Mersenne Collapse

Formalizes Proposition 3 (`prop:mersenne`) of the XOR Collatz preprint in pure-kernel Lean 4:

For every integer `m ≥ 1`:
1. `h (2 ^ m - 1) = 3 * 2 ^ m` (and `T (2 ^ m - 1) = 3 * 2 ^ m`).
2. `m` consecutive halvings satisfy `T^[k] (3 * 2 ^ m) = 3 * 2 ^ (m - k)` for all `k ≤ m`.
3. `2 ^ m - 1` has first positive time `m + 1` at `3` (`T^[m + 1] (2 ^ m - 1) = 3`, and
   `T^[t] (2 ^ m - 1) ≠ 3` for all `1 ≤ t ≤ m`, returning to `3` after `3` steps when `m = 2`).
-/

@[expose] public section

namespace XorCollatz

/-- Binary cancellation for Mersenne numbers `2^m - 1`: `h(2^m - 1) = 3 * 2^m` for `m ≥ 1`. -/
theorem h_mersenne {m : ℕ} (hm : 1 ≤ m) : h (2 ^ m - 1) = 3 * 2 ^ m := by
  unfold h
  have h2m_ge : 2 ≤ 2 ^ m := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    simpa using this
  have h3 : 3 * (2 ^ m - 1) + 1 = 2 ^ (m + 1) + (2 ^ m - 2) := by
    rw [Nat.pow_succ]; omega
  have h2 : 2 * (2 ^ m - 1) = 2 ^ m + (2 ^ m - 2) := by omega
  have h3m : 3 * 2 ^ m = 2 ^ (m + 1) + 2 ^ m := by rw [Nat.pow_succ]; ring
  rw [h3, h2, h3m]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  -- Split by `i < m`, `i = m`, `i = m + 1`, `i ≥ m + 2`.
  have hrem_lt : 2 ^ m - 2 < 2 ^ m := by omega
  have h2m_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have h2m1_pos : 0 < 2 ^ (m + 1) := Nat.two_pow_pos (m + 1)
  have hpow1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
  by_cases hlt : i < m
  · -- Below bit `m`, adding multiples of `2^m` does not change bit `i`.
    have hpow1' : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [Nat.pow_succ]
    have hmod1 : (2 ^ (m + 1) + (2 ^ m - 2)) % 2 ^ m = (2 ^ m - 2) % 2 ^ m := by
      rw [hpow1', Nat.mul_add_mod]
    have hmod2 : (2 ^ m + (2 ^ m - 2)) % 2 ^ m = (2 ^ m - 2) % 2 ^ m := by
      rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
    have hmod3 : (2 ^ (m + 1) + 2 ^ m) % 2 ^ m = 0 := by
      have : 2 ^ (m + 1) + 2 ^ m = 2 ^ m * 3 := by omega
      rw [this, Nat.mul_mod_right]
    have tb1 : (2 ^ (m + 1) + (2 ^ m - 2)).testBit i = (2 ^ m - 2).testBit i := by
      have h := congr_arg (fun z => z.testBit i) hmod1
      simp only [Nat.testBit_mod_two_pow, hlt, decide_true, Bool.true_and] at h
      exact h
    have tb2 : (2 ^ m + (2 ^ m - 2)).testBit i = (2 ^ m - 2).testBit i := by
      have h := congr_arg (fun z => z.testBit i) hmod2
      simp only [Nat.testBit_mod_two_pow, hlt, decide_true, Bool.true_and] at h
      exact h
    have tb3 : (2 ^ (m + 1) + 2 ^ m).testBit i = false := by
      have h := congr_arg (fun z => z.testBit i) hmod3
      simp only [Nat.testBit_mod_two_pow, hlt, decide_true, Bool.true_and, Nat.zero_testBit] at h
      exact h
    rw [tb1, tb2, tb3, Bool.xor_self]
  · by_cases heqm : i = m
    · subst i
      have d1 : (2 ^ (m + 1) + (2 ^ m - 2)) / 2 ^ m = 2 := by
        rw [hpow1, show 2 * 2 ^ m + (2 ^ m - 2) = (2 ^ m - 2) + 2 ^ m * 2 by ring,
          Nat.add_mul_div_left _ _ h2m_pos, Nat.div_eq_of_lt hrem_lt, zero_add]
      have d2 : (2 ^ m + (2 ^ m - 2)) / 2 ^ m = 1 := by
        rw [show 2 ^ m + (2 ^ m - 2) = (2 ^ m - 2) + 2 ^ m * 1 by ring,
          Nat.add_mul_div_left _ _ h2m_pos, Nat.div_eq_of_lt hrem_lt, zero_add]
      have d3 : (2 ^ (m + 1) + 2 ^ m) / 2 ^ m = 3 := by
        rw [show 2 ^ (m + 1) + 2 ^ m = 0 + 2 ^ m * 3 by omega,
          Nat.add_mul_div_left _ _ h2m_pos]; simp
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq, d1, d2, d3]
      decide
    · by_cases heqm1 : i = m + 1
      · subst i
        have d1 : (2 ^ (m + 1) + (2 ^ m - 2)) / 2 ^ (m + 1) = 1 := by
          have hlt' : 2 ^ m - 2 < 2 ^ (m + 1) := by omega
          rw [show 2 ^ (m + 1) + (2 ^ m - 2) = (2 ^ m - 2) + 2 ^ (m + 1) * 1 by ring,
            Nat.add_mul_div_left _ _ h2m1_pos, Nat.div_eq_of_lt hlt', zero_add]
        have d2 : (2 ^ m + (2 ^ m - 2)) / 2 ^ (m + 1) = 0 :=
          Nat.div_eq_of_lt (by omega)
        have d3 : (2 ^ (m + 1) + 2 ^ m) / 2 ^ (m + 1) = 1 := by
          rw [show 2 ^ (m + 1) + 2 ^ m = 2 ^ m + 2 ^ (m + 1) * 1 by ring,
            Nat.add_mul_div_left _ _ h2m1_pos, Nat.div_eq_of_lt (by omega : 2 ^ m < 2 ^ (m + 1)),
            zero_add]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          Nat.testBit_eq_decide_div_mod_eq, d1, d2, d3]
        decide
      · have hge2 : m + 2 ≤ i := by omega
        have hpow2 : 2 ^ (m + 2) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge2
        have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [Nat.pow_succ, Nat.pow_succ]; ring
        have lt1 : 2 ^ (m + 1) + (2 ^ m - 2) < 2 ^ i := by omega
        have lt2 : 2 ^ m + (2 ^ m - 2) < 2 ^ i := by omega
        have lt3 : 2 ^ (m + 1) + 2 ^ m < 2 ^ i := by omega
        rw [Nat.testBit_eq_false_of_lt lt1, Nat.testBit_eq_false_of_lt lt2,
          Nat.testBit_eq_false_of_lt lt3]
        rfl

theorem T_mersenne {m : ℕ} (hm : 1 ≤ m) : T (2 ^ m - 1) = 3 * 2 ^ m := by
  have h2m_ge : 2 ≤ 2 ^ m := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    simpa using this
  have h2m_even : 2 ^ m % 2 = 0 := by
    have heq : m = (m - 1) + 1 := by omega
    conv_lhs => rw [heq, Nat.pow_succ]
    omega
  have hodd : (2 ^ m - 1) % 2 = 1 := by omega
  rw [T_odd hodd, h_mersenne hm]

/-- Halving descent: `T^[k] (3 * 2^m) = 3 * 2^(m - k)` for all `k ≤ m`. -/
theorem T_iterate_three_mul_pow_two (m : ℕ) :
    ∀ k : ℕ, k ≤ m → T^[k] (3 * 2 ^ m) = 3 * 2 ^ (m - k) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hpow : 2 ^ (m - k) = 2 * 2 ^ (m - (k + 1)) := by
      have heq : m - k = (m - (k + 1)) + 1 := by omega
      conv_lhs => rw [heq, Nat.pow_succ]
      ring
    rw [hpow]
    have heven : (3 * (2 * 2 ^ (m - (k + 1)))) % 2 = 0 := by omega
    rw [T_even heven]
    omega

/-- `2^m - 1` reaches `3` after `m + 1` plain steps for every `m ≥ 1`. -/
theorem mersenne_reaches_three {m : ℕ} (hm : 1 ≤ m) :
    T^[m + 1] (2 ^ m - 1) = 3 := by
  rw [Function.iterate_succ_apply, T_mersenne hm, T_iterate_three_mul_pow_two m m le_rfl]
  simp

/-- Intermediate iterates before first positive visit to `3` (first return at `m = 2`): for `1 ≤ t ≤ m`, `T^[t] (2^m - 1) = 3 * 2^(m + 1 - t) > 3`. -/
theorem mersenne_orbit_before_three {m t : ℕ} (hm : 1 ≤ m) (ht1 : 1 ≤ t) (htm : t ≤ m) :
    T^[t] (2 ^ m - 1) = 3 * 2 ^ (m + 1 - t) ∧ 3 < T^[t] (2 ^ m - 1) := by
  have hts : t = (t - 1) + 1 := by omega
  have heq : T^[t] (2 ^ m - 1) = 3 * 2 ^ (m + 1 - t) := by
    conv_lhs => rw [hts]
    rw [Function.iterate_succ_apply, T_mersenne hm,
      T_iterate_three_mul_pow_two m (t - 1) (by omega)]
    have : m - (t - 1) = m + 1 - t := by omega
    rw [this]
  have hge : 2 ≤ 2 ^ (m + 1 - t) := by
    have : 2 ^ 1 ≤ 2 ^ (m + 1 - t) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  exact ⟨heq, by omega⟩

/-- **Proposition 3 (`prop:mersenne`, bundled):** For every `m ≥ 1`, `h(2^m - 1) = 3 * 2^m`,
`T^[m + 1] (2^m - 1) = 3`, and no intermediate step `1 ≤ t ≤ m` equals `3`. -/
theorem proposition3_mersenne_collapse {m : ℕ} (hm : 1 ≤ m) :
    h (2 ^ m - 1) = 3 * 2 ^ m ∧
    T^[m + 1] (2 ^ m - 1) = 3 ∧
    (∀ t : ℕ, 1 ≤ t → t ≤ m → T^[t] (2 ^ m - 1) ≠ 3) := by
  refine ⟨h_mersenne hm, mersenne_reaches_three hm, fun t ht1 htm => ?_⟩
  have hgt := (mersenne_orbit_before_three hm ht1 htm).2
  omega

end XorCollatz
