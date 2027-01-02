/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XorCollatz.Defs

import Mathlib.Tactic

/-!
# Theorem 2: The `11`-Regime, Exact Bit-Length Walk, and Cycle Balance

Formalizes Theorem 2 (`thm:walk`) of the XOR Collatz preprint in pure-kernel Lean 4:

1. Closure and exact bit-length steps: if `x` lies in the `11`-regime, then `T(x)` lies in
   the `11`-regime, with `bitLen(T x) = bitLen x + 2` for odd `x` and `bitLen(T x) = bitLen x - 1`
   for even `x` (and under `S`, `+1` for odd `x` and `-1` for even `x`).
2. Universal entry: every `n ≥ 1` enters the `11`-regime within `≤ 2 * bitLen n - 1` plain steps.
3. For x in the 11-regime the length change is 2O − E. For N ≥ 1 this equals (3q − 1)N, with
   algebraic neutral point `3 * (1/3) - 1 = 0`. Here `q` is the proportion of odd plain steps;
   `q = 1/3` is the plain-step odd share obtained when shortcut-step parities are evenly split.
   This is a deterministic identity, not a probabilistic theorem.
4. Cycle balance: every plain cycle `IsCycle x p` lies entirely in the `11`-regime, satisfies
   `evenSteps x p = 2 * oddSteps x p` and `p = 3 * oddSteps x p` (with `oddSteps x p ≥ 1`), and
   induces a balanced even-length shortcut cycle `IsShortcutCycle y L` with `3 * L = 2 * p` and
   `L = 2 * shortcutOddSteps y L`.
-/

@[expose] public section

namespace XorCollatz

/-! ## Section 1: Bitwise Helpers for Top-Bit Analysis -/

theorem lt_two_pow_of_testBit_eq_false {n k : ℕ} (h : ∀ i : ℕ, k ≤ i → n.testBit i = false) :
    n < 2 ^ k := by
  by_contra hge
  push Not at hge
  have hpos : 1 ≤ n := le_trans Nat.one_le_two_pow hge
  have hle : k + 1 ≤ bitLen n := (le_bitLen_iff hpos (by omega)).mpr (by simpa using hge)
  have htop := testBit_top_of_bitLen hpos
  have hfalse := h (bitLen n - 1) (by omega)
  rw [hfalse] at htop
  cases htop

/-- Core leading-bits lemma: if `2^(L + 1) ≤ a < 3 · 2^L` and `2^L ≤ b < 2^(L + 1)` with `L ≥ 2`,
then `a ⊕ b` has leading digits `11` and bit length `L + 2`. -/
theorem xor_in11Regime_of_bounds {a b L : ℕ} (hL : 2 ≤ L)
    (ha_lo : 2 ^ (L + 1) ≤ a) (ha_hi : a < 3 * 2 ^ L)
    (hb_lo : 2 ^ L ≤ b) (hb_hi : b < 2 ^ (L + 1)) :
    in11Regime (a ^^^ b) ∧ bitLen (a ^^^ b) = L + 2 := by
  set z := a ^^^ b
  have hpow1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ]; ring
  have hpow2 : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [Nat.pow_succ, Nat.pow_succ]; ring
  have h2L_pos : 0 < 2 ^ L := Nat.two_pow_pos L
  have h2L1_pos : 0 < 2 ^ (L + 1) := Nat.two_pow_pos (L + 1)
  have hz_lt : z < 2 ^ (L + 2) := by
    apply lt_two_pow_of_testBit_eq_false
    intro i hi
    rw [Nat.testBit_xor]
    have ha_lt : a < 2 ^ i := lt_of_lt_of_le (by omega : a < 2 ^ (L + 2))
      (Nat.pow_le_pow_right (by omega) hi)
    have hb_lt : b < 2 ^ i := lt_of_lt_of_le (by omega : b < 2 ^ (L + 2))
      (Nat.pow_le_pow_right (by omega) hi)
    rw [Nat.testBit_eq_false_of_lt ha_lt, Nat.testBit_eq_false_of_lt hb_lt]
    rfl
  have ha_bit1 : a.testBit (L + 1) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h1 : 1 ≤ a / 2 ^ (L + 1) := (Nat.le_div_iff_mul_le h2L1_pos).mpr (by omega)
    have h2 : a / 2 ^ (L + 1) < 2 := (Nat.div_lt_iff_lt_mul h2L1_pos).mpr (by omega)
    have hdiv : a / 2 ^ (L + 1) = 1 := by omega
    simp [hdiv]
  have hb_bit1 : b.testBit (L + 1) = false := Nat.testBit_eq_false_of_lt hb_hi
  have hz_bit1 : z.testBit (L + 1) = true := by
    rw [Nat.testBit_xor, ha_bit1, hb_bit1]; rfl
  have ha_bit0 : a.testBit L = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h1 : 2 ≤ a / 2 ^ L := (Nat.le_div_iff_mul_le h2L_pos).mpr (by omega)
    have h2 : a / 2 ^ L < 3 := (Nat.div_lt_iff_lt_mul h2L_pos).mpr (by omega)
    have hdiv : a / 2 ^ L = 2 := by omega
    simp [hdiv]
  have hb_bit0 : b.testBit L = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h1 : 1 ≤ b / 2 ^ L := (Nat.le_div_iff_mul_le h2L_pos).mpr (by omega)
    have h2 : b / 2 ^ L < 2 := (Nat.div_lt_iff_lt_mul h2L_pos).mpr (by omega)
    have hdiv : b / 2 ^ L = 1 := by omega
    simp [hdiv]
  have hz_bit0 : z.testBit L = true := by
    rw [Nat.testBit_xor, ha_bit0, hb_bit0]; rfl
  have hz_div_lt : z / 2 ^ L < 4 := (Nat.div_lt_iff_lt_mul h2L_pos).mpr (by omega)
  have hz_div_ge2 : 2 ≤ z / 2 ^ L := by
    have hge : 2 ^ (L + 1) ≤ z := two_pow_le_of_testBit hz_bit1
    exact (Nat.le_div_iff_mul_le h2L_pos).mpr (by omega)
  have hz_div_odd : (z / 2 ^ L) % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hz_bit0
    simpa using hz_bit0
  have hz_div_eq : z / 2 ^ L = 3 := by omega
  have hz_ge : 3 * 2 ^ L ≤ z := by
    have := Nat.div_add_mod z (2 ^ L)
    rw [hz_div_eq] at this
    omega
  have hz_pos : 1 ≤ z := by omega
  have hbitLen_z : bitLen z = L + 2 := by
    rw [bitLen_eq_iff hz_pos]
    refine ⟨by omega, ?_, hz_lt⟩
    have : L + 2 - 1 = L + 1 := by omega
    rw [this]
    omega
  have hz_ge3 : 3 ≤ z := by
    have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    omega
  refine ⟨⟨hz_ge3, ?_, ?_⟩, hbitLen_z⟩
  · rw [hbitLen_z]
    simpa using hz_ge
  · rw [hbitLen_z]
    exact hz_lt

theorem in11Regime_bitLen_ge_two {x : ℕ} (hx : in11Regime x) : 2 ≤ bitLen x := by
  have h3 : 3 ≤ x := hx.1
  have hpos : 1 ≤ x := by omega
  rw [le_bitLen_iff hpos (by omega)]
  omega

theorem in11Regime_iff_top_bits (x : ℕ) :
    in11Regime x ↔ 3 ≤ x ∧ x.testBit (bitLen x - 1) = true ∧ x.testBit (bitLen x - 2) = true := by
  constructor
  · intro hx
    have h3 : 3 ≤ x := hx.1
    have hpos : 1 ≤ x := by omega
    have hL : 2 ≤ bitLen x := in11Regime_bitLen_ge_two hx
    refine ⟨h3, testBit_top_of_bitLen hpos, ?_⟩
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h2pos : 0 < 2 ^ (bitLen x - 2) := Nat.two_pow_pos _
    have hpow : 2 ^ bitLen x = 4 * 2 ^ (bitLen x - 2) := by
      have heq : bitLen x = (bitLen x - 2) + 2 := by omega
      conv_lhs => rw [heq, Nat.pow_succ, Nat.pow_succ]
      ring
    have hxlt : x < 2 ^ bitLen x := hx.2.2
    have h1 : 3 ≤ x / 2 ^ (bitLen x - 2) := (Nat.le_div_iff_mul_le h2pos).mpr hx.2.1
    have h2 : x / 2 ^ (bitLen x - 2) < 4 := (Nat.div_lt_iff_lt_mul h2pos).mpr (by omega)
    have hdiv : x / 2 ^ (bitLen x - 2) = 3 := by omega
    simp [hdiv]
  · rintro ⟨h3, _, hbit2⟩
    have hpos : 1 ≤ x := by omega
    have hL : 2 ≤ bitLen x := (le_bitLen_iff hpos (by omega)).mpr (by omega)
    have hlo : 2 ^ (bitLen x - 1) ≤ x := two_pow_pred_bitLen_le hpos
    have hhi : x < 2 ^ bitLen x := lt_two_pow_bitLen hpos
    have h2pos : 0 < 2 ^ (bitLen x - 2) := Nat.two_pow_pos _
    have hpow1 : 2 ^ (bitLen x - 1) = 2 * 2 ^ (bitLen x - 2) := by
      have heq : bitLen x - 1 = (bitLen x - 2) + 1 := by omega
      conv_lhs => rw [heq, Nat.pow_succ]
      ring
    have hpow2 : 2 ^ bitLen x = 4 * 2 ^ (bitLen x - 2) := by
      have heq : bitLen x = (bitLen x - 2) + 2 := by omega
      conv_lhs => rw [heq, Nat.pow_succ, Nat.pow_succ]
      ring
    have h1 : 2 ≤ x / 2 ^ (bitLen x - 2) := (Nat.le_div_iff_mul_le h2pos).mpr (by omega)
    have h2 : x / 2 ^ (bitLen x - 2) < 4 := (Nat.div_lt_iff_lt_mul h2pos).mpr (by omega)
    have hodd : (x / 2 ^ (bitLen x - 2)) % 2 = 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hbit2
      simpa using hbit2
    have hdiv : x / 2 ^ (bitLen x - 2) = 3 := by omega
    have hge : 3 * 2 ^ (bitLen x - 2) ≤ x := by
      have := Nat.div_add_mod x (2 ^ (bitLen x - 2))
      rw [hdiv] at this
      omega
    exact ⟨h3, hge, hhi⟩

/-! ## Section 2: Part 1 — Closure and Exact `+2 / -1` Bit-Length Steps -/

/-- If `x` is even and in the `11`-regime, then `T x = x / 2` stays in the `11`-regime
with `bitLen (T x) = bitLen x - 1`. -/
theorem in11Regime_and_bitLen_T_even {x : ℕ} (hx : in11Regime x) (he : x % 2 = 0) :
    in11Regime (T x) ∧ bitLen (T x) = bitLen x - 1 := by
  have h3 : 3 ≤ x := hx.1
  have h4 : 4 ≤ x := by omega
  have hL : 3 ≤ bitLen x := (le_bitLen_iff (by omega) (by omega)).mpr (by omega)
  rw [T_even he]
  have hbl : bitLen (x / 2) = bitLen x - 1 := bitLen_div_two (by omega)
  have hlo : 3 * 2 ^ (bitLen x - 2) ≤ x := hx.2.1
  have hhi : x < 2 ^ bitLen x := hx.2.2
  have hpow1 : 2 ^ (bitLen x - 2) = 2 * 2 ^ (bitLen x - 3) := by
    have heq : bitLen x - 2 = (bitLen x - 3) + 1 := by omega
    conv_lhs => rw [heq, Nat.pow_succ]
    ring
  have hpow2 : 2 ^ bitLen x = 2 * 2 ^ (bitLen x - 1) := by
    have heq : bitLen x = (bitLen x - 1) + 1 := by omega
    conv_lhs => rw [heq, Nat.pow_succ]
    ring
  have hsub : bitLen x - 1 - 2 = bitLen x - 3 := by omega
  have h2ge : 1 ≤ 2 ^ (bitLen x - 3) := Nat.one_le_two_pow
  refine ⟨⟨by omega, ?_, ?_⟩, hbl⟩
  · rw [hbl, hsub]; omega
  · rw [hbl]; omega

/-- If `x` is odd and in the `11`-regime, then `T x = h x` stays in the `11`-regime
with `bitLen (T x) = bitLen x + 2`. -/
theorem in11Regime_and_bitLen_T_odd {x : ℕ} (hx : in11Regime x) (ho : x % 2 = 1) :
    in11Regime (T x) ∧ bitLen (T x) = bitLen x + 2 := by
  rw [T_odd ho]
  unfold h
  set L := bitLen x
  have hL : 2 ≤ L := in11Regime_bitLen_ge_two hx
  have hlo : 3 * 2 ^ (L - 2) ≤ x := hx.2.1
  have hhi : x < 2 ^ L := hx.2.2
  have hpow_L : 2 ^ L = 4 * 2 ^ (L - 2) := by
    have heq : L = (L - 2) + 2 := by omega
    conv_lhs => rw [heq, Nat.pow_succ, Nat.pow_succ]
    ring
  have hpow_L1 : 2 ^ (L + 1) = 8 * 2 ^ (L - 2) := by
    rw [Nat.pow_succ, hpow_L]; ring
  have h2ge : 1 ≤ 2 ^ (L - 2) := Nat.one_le_two_pow
  have ha_lo : 2 ^ (L + 1) ≤ 3 * x + 1 := by omega
  have ha_hi : 3 * x + 1 < 3 * 2 ^ L := by omega
  have hb_lo : 2 ^ L ≤ 2 * x := by omega
  have hb_hi : 2 * x < 2 ^ (L + 1) := by omega
  exact xor_in11Regime_of_bounds hL ha_lo ha_hi hb_lo hb_hi

theorem in11Regime_T {x : ℕ} (hx : in11Regime x) : in11Regime (T x) := by
  by_cases he : x % 2 = 0
  · exact (in11Regime_and_bitLen_T_even hx he).1
  · exact (in11Regime_and_bitLen_T_odd hx (by omega)).1

theorem bitLen_T_odd_of_in11 {x : ℕ} (hx : in11Regime x) (ho : x % 2 = 1) :
    bitLen (T x) = bitLen x + 2 :=
  (in11Regime_and_bitLen_T_odd hx ho).2

theorem bitLen_T_even_of_in11 {x : ℕ} (hx : in11Regime x) (he : x % 2 = 0) :
    bitLen (T x) = bitLen x - 1 :=
  (in11Regime_and_bitLen_T_even hx he).2

theorem in11Regime_T_iterate {x : ℕ} (hx : in11Regime x) (t : ℕ) :
    in11Regime (T^[t] x) := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact in11Regime_T ih

theorem in11Regime_S {x : ℕ} (hx : in11Regime x) : in11Regime (S x) := by
  by_cases he : x % 2 = 0
  · rw [S_eq_T_of_even he]; exact in11Regime_T hx
  · rw [S_eq_T_two_of_odd (by omega)]; exact in11Regime_T (in11Regime_T hx)

theorem bitLen_S_odd_of_in11 {x : ℕ} (hx : in11Regime x) (ho : x % 2 = 1) :
    bitLen (S x) = bitLen x + 1 := by
  rw [S_eq_T_two_of_odd ho]
  have h1 := in11Regime_and_bitLen_T_odd hx ho
  have he : T x % 2 = 0 := by rw [T_odd ho]; exact h_even_of_odd ho
  have h2 := in11Regime_and_bitLen_T_even h1.1 he
  omega

theorem bitLen_S_even_of_in11 {x : ℕ} (hx : in11Regime x) (he : x % 2 = 0) :
    bitLen (S x) = bitLen x - 1 := by
  rw [S_eq_T_of_even he]
  exact bitLen_T_even_of_in11 hx he

theorem in11Regime_S_iterate {x : ℕ} (hx : in11Regime x) (t : ℕ) :
    in11Regime (S^[t] x) := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact in11Regime_S ih

/-! ## Section 3: Part 2 — Universal Entry Within `2 * bitLen n - 1` Steps -/

/-- Outside the `11`-regime with `n ≥ 2`, either `T n` immediately enters the `11`-regime
(1 step), or `T n` (even) / `T (T n)` (odd) strictly decreases `bitLen`. -/
theorem outside_11Regime_progress {n : ℕ} (hn : 2 ≤ n) (hout : ¬ in11Regime n) :
    in11Regime (T n) ∨
    bitLen (T n) ≤ bitLen n - 1 ∨
    bitLen (T (T n)) ≤ bitLen n - 1 := by
  set L := bitLen n
  have h1 : 1 ≤ n := by omega
  have hL : 2 ≤ L := (le_bitLen_iff h1 (by omega)).mpr (by omega)
  have hlo : 2 ^ (L - 1) ≤ n := two_pow_pred_bitLen_le h1
  have hhi : n < 2 ^ L := lt_two_pow_bitLen h1
  by_cases he : n % 2 = 0
  · right; left
    rw [T_even he, bitLen_div_two hn]
  · have ho : n % 2 = 1 := by omega
    have h3 : 3 ≤ n := by omega
    have hlt_11 : n < 3 * 2 ^ (L - 2) := by
      by_contra hge
      push Not at hge
      exact hout ⟨h3, hge, hhi⟩
    have hpow_L : 2 ^ L = 4 * 2 ^ (L - 2) := by
      have heq : L = (L - 2) + 2 := by omega
      conv_lhs => rw [heq, Nat.pow_succ, Nat.pow_succ]
      ring
    have hpow_L1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ]; ring
    have hpow_Lm1 : 2 ^ L = 2 * 2 ^ (L - 1) := by
      have heq : L = (L - 1) + 1 := by omega
      conv_lhs => rw [heq, Nat.pow_succ]
      ring
    have h2ge : 1 ≤ 2 ^ (L - 2) := Nat.one_le_two_pow
    by_cases hbig : 2 ^ (L + 1) ≤ 3 * n + 1
    · left
      rw [T_odd ho]
      unfold h
      have ha_hi : 3 * n + 1 < 3 * 2 ^ L := by omega
      have hb_lo : 2 ^ L ≤ 2 * n := by omega
      have hb_hi : 2 * n < 2 ^ (L + 1) := by omega
      exact (xor_in11Regime_of_bounds hL hbig ha_hi hb_lo hb_hi).1
    · right; right
      push Not at hbig
      rw [T_odd ho, T_even (h_even_of_odd ho)]
      have hh_lt : h n < 2 ^ L := by
        apply lt_two_pow_of_testBit_eq_false
        intro i hi
        unfold h
        rw [Nat.testBit_xor]
        by_cases hgt : L + 1 ≤ i
        · have ha_lt : 3 * n + 1 < 2 ^ i := lt_of_lt_of_le hbig
            (Nat.pow_le_pow_right (by omega) hgt)
          have hb_lt : 2 * n < 2 ^ i := lt_of_lt_of_le (by omega : 2 * n < 2 ^ (L + 1))
            (Nat.pow_le_pow_right (by omega) hgt)
          rw [Nat.testBit_eq_false_of_lt ha_lt, Nat.testBit_eq_false_of_lt hb_lt]; rfl
        · have hieq : i = L := by omega
          subst hieq
          have h2L_pos : 0 < 2 ^ L := Nat.two_pow_pos L
          have ha_lo : 2 ^ L ≤ 3 * n + 1 := by omega
          have hb_lo : 2 ^ L ≤ 2 * n := by omega
          have hb_hi : 2 * n < 2 ^ (L + 1) := by omega
          have ha_div : (3 * n + 1) / 2 ^ L = 1 := by
            have d1 : 1 ≤ (3 * n + 1) / 2 ^ L := (Nat.le_div_iff_mul_le h2L_pos).mpr (by omega)
            have d2 : (3 * n + 1) / 2 ^ L < 2 := (Nat.div_lt_iff_lt_mul h2L_pos).mpr (by omega)
            omega
          have hb_div : (2 * n) / 2 ^ L = 1 := by
            have d1 : 1 ≤ (2 * n) / 2 ^ L := (Nat.le_div_iff_mul_le h2L_pos).mpr (by omega)
            have d2 : (2 * n) / 2 ^ L < 2 := (Nat.div_lt_iff_lt_mul h2L_pos).mpr (by omega)
            omega
          have ha_bit : (3 * n + 1).testBit L = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq, ha_div]; decide
          have hb_bit : (2 * n).testBit L = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq, hb_div]; decide
          rw [ha_bit, hb_bit]; rfl
      have hdiv_lt : h n / 2 < 2 ^ (L - 1) := by omega
      by_cases h0 : h n / 2 = 0
      · rw [h0, bitLen_zero]; omega
      · exact (bitLen_le_iff (by omega)).mpr hdiv_lt

/-- **Theorem 2, Part 2 (Universal entry):** every positive integer `n ≥ 1` enters the
`11`-regime within at most `2 * bitLen n - 1` plain steps. -/
theorem universal_entry_11Regime {n : ℕ} (hn : 1 ≤ n) :
    ∃ t : ℕ, t ≤ 2 * bitLen n - 1 ∧ in11Regime (T^[t] n) := by
  induction hL : bitLen n using Nat.strong_induction_on generalizing n with
  | h L ih =>
    by_cases hin : in11Regime n
    · exact ⟨0, by omega, hin⟩
    · by_cases hn1 : n = 1
      · subst hn1
        have hL1 : L = 1 := by rw [← hL, bitLen_one]
        refine ⟨1, by omega, ?_⟩
        decide
      · have hn2 : 2 ≤ n := by omega
        have hL2 : 2 ≤ L := by
          rw [← hL]
          exact (le_bitLen_iff hn (by omega)).mpr (by omega)
        rcases outside_11Regime_progress hn2 hin with h1 | h2 | h3
        · exact ⟨1, by omega, by simpa using h1⟩
        · have hpos1 : 1 ≤ T n := T_pos hn
          have hlt1 : bitLen (T n) < L := by omega
          rcases ih (bitLen (T n)) hlt1 hpos1 rfl with ⟨t, ht, hin'⟩
          refine ⟨t + 1, by omega, ?_⟩
          simpa [Function.iterate_succ_apply] using hin'
        · have hpos2 : 1 ≤ T (T n) := T_pos (T_pos hn)
          have hlt2 : bitLen (T (T n)) < L := by omega
          rcases ih (bitLen (T (T n))) hlt2 hpos2 rfl with ⟨t, ht, hin'⟩
          refine ⟨t + 2, by omega, ?_⟩
          rw [Function.iterate_add_apply]
          simpa using hin'

/-! ## Section 4: Part 3 — Exact Bit-Length Walk, Drift, and Cycle Balance -/

/-- Number of odd plain steps among the first `N` steps starting from `x`. -/
def oddSteps (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | N + 1 => oddSteps x N + if (T^[N] x) % 2 = 1 then 1 else 0

/-- Number of halving (even) plain steps among the first `N` steps starting from `x`. -/
def evenSteps (x N : ℕ) : ℕ :=
  N - oddSteps x N

theorem oddSteps_le (x N : ℕ) : oddSteps x N ≤ N := by
  induction N with
  | zero => simp [oddSteps]
  | succ N ih =>
    unfold oddSteps
    split_ifs <;> omega

theorem oddSteps_add_evenSteps (x N : ℕ) : oddSteps x N + evenSteps x N = N := by
  unfold evenSteps
  have := oddSteps_le x N
  omega

/-- Exact integer bit-length walk in the `11`-regime: after `N` plain steps with `O` odd steps
and `E = N - O` halvings, `bitLen(T^[N] x) - bitLen x = 2 * O - E`. -/
theorem bitLen_walk_in11 {x : ℕ} (hx : in11Regime x) (N : ℕ) :
    (bitLen (T^[N] x) : ℤ) - (bitLen x : ℤ) =
      2 * (oddSteps x N : ℤ) - (evenSteps x N : ℤ) := by
  induction N with
  | zero => simp [oddSteps, evenSteps]
  | succ N ih =>
    have hcur : in11Regime (T^[N] x) := in11Regime_T_iterate hx N
    have hLcur : 2 ≤ bitLen (T^[N] x) := in11Regime_bitLen_ge_two hcur
    have hsum_prev := oddSteps_add_evenSteps x N
    have hsum_next := oddSteps_add_evenSteps x (N + 1)
    rw [Function.iterate_succ_apply']
    by_cases ho : (T^[N] x) % 2 = 1
    · have hbl := bitLen_T_odd_of_in11 hcur ho
      have hodd : oddSteps x (N + 1) = oddSteps x N + 1 := by simp [oddSteps, ho]
      have heven : evenSteps x (N + 1) = evenSteps x N := by omega
      rw [hbl, hodd, heven]
      push_cast
      linarith
    · have he : (T^[N] x) % 2 = 0 := by omega
      have hbl := bitLen_T_even_of_in11 hcur he
      have hodd : oddSteps x (N + 1) = oddSteps x N := by simp [oddSteps, ho]
      have heven : evenSteps x (N + 1) = evenSteps x N + 1 := by omega
      rw [hbl, hodd, heven]
      have hsub : ((bitLen (T^[N] x) - 1 : ℕ) : ℤ) = (bitLen (T^[N] x) : ℤ) - 1 := by omega
      rw [hsub]
      push_cast
      linarith

/-- Rational drift form: `bitLen(T^[N] x) - bitLen x = (3 * q - 1) * N` where `q = O / N`. -/
theorem bitLen_walk_drift_rat {x : ℕ} (hx : in11Regime x) {N : ℕ} (hN : 1 ≤ N) :
    (bitLen (T^[N] x) : ℚ) - (bitLen x : ℚ) =
      (3 * ((oddSteps x N : ℚ) / (N : ℚ)) - 1) * (N : ℚ) := by
  have hint := bitLen_walk_in11 hx N
  have hsum := oddSteps_add_evenSteps x N
  have hrat : (bitLen (T^[N] x) : ℚ) - (bitLen x : ℚ) =
      2 * (oddSteps x N : ℚ) - (evenSteps x N : ℚ) := by
    exact_mod_cast hint
  have hsumq : (oddSteps x N : ℚ) + (evenSteps x N : ℚ) = (N : ℚ) := by
    exact_mod_cast hsum
  have hNne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hrat]
  field_simp [hNne]
  linarith

/-- Algebraic neutral point of the drift coefficient: at plain-step odd share `q = 1/3`
(the share obtained when shortcut-step parities are evenly split), `3q - 1 = 0`. This is an
arithmetic identity, not a probabilistic statement. -/
theorem fair_coin_drift_zero : (3 : ℚ) * (1 / 3 : ℚ) - 1 = 0 := by
  norm_num

theorem T_iterate_mul_eq_self {x p : ℕ} (hcyc : T^[p] x = x) (m : ℕ) :
    T^[m * p] x = x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hcyc]

/-- Every element of a positive `T`-cycle lies in the `11`-regime. -/
theorem cycle_in_11Regime {x p : ℕ} (hc : IsCycle x p) : in11Regime x := by
  rcases hc with ⟨hx, hp, hcyc⟩
  rcases universal_entry_11Regime hx with ⟨t, _, hin⟩
  have hmp : t ≤ t * p := Nat.le_mul_of_pos_right t (by omega)
  have heq : T^[t * p - t] (T^[t] x) = x := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmp]
    exact T_iterate_mul_eq_self hcyc t
  rw [← heq]
  exact in11Regime_T_iterate hin (t * p - t)

/-- Exact `2:1` halving-to-odd ratio on every plain `T`-cycle: `E = 2 * O`. -/
theorem cycle_even_eq_two_odd {x p : ℕ} (hc : IsCycle x p) :
    evenSteps x p = 2 * oddSteps x p := by
  have hin := cycle_in_11Regime hc
  have hwalk := bitLen_walk_in11 hin p
  rw [hc.2.2] at hwalk
  omega

/-- Every plain `T`-cycle has period `p = 3 * O` with `O ≥ 1`. -/
theorem cycle_period_eq_three_odd {x p : ℕ} (hc : IsCycle x p) :
    p = 3 * oddSteps x p ∧ 1 ≤ oddSteps x p := by
  have heq := cycle_even_eq_two_odd hc
  have hsum := oddSteps_add_evenSteps x p
  have hp := hc.2.1
  omega

/-! ## Section 5: Shortcut-Cycle Balance and Plain-to-Shortcut Equivalence -/

/-- Number of odd shortcut steps among the first `L` shortcut steps starting from `x`. -/
def shortcutOddSteps (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => shortcutOddSteps x L + if (S^[L] x) % 2 = 1 then 1 else 0

/-- Number of even shortcut steps among the first `L` shortcut steps starting from `x`. -/
def shortcutEvenSteps (x L : ℕ) : ℕ :=
  L - shortcutOddSteps x L

theorem shortcutOddSteps_le (x L : ℕ) : shortcutOddSteps x L ≤ L := by
  induction L with
  | zero => simp [shortcutOddSteps]
  | succ L ih =>
    unfold shortcutOddSteps
    split_ifs <;> omega

theorem shortcutOddSteps_add_even (x L : ℕ) :
    shortcutOddSteps x L + shortcutEvenSteps x L = L := by
  unfold shortcutEvenSteps
  have := shortcutOddSteps_le x L
  omega

/-- Exact step-count link between `S` and `T`: `S^[L] x = T^[L + shortcutOddSteps x L] x`. -/
theorem S_iterate_eq_T_iterate (x L : ℕ) :
    S^[L] x = T^[L + shortcutOddSteps x L] x := by
  induction L with
  | zero => simp [shortcutOddSteps]
  | succ L ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases ho : (S^[L] x) % 2 = 1
    · have hodd : shortcutOddSteps x (L + 1) = shortcutOddSteps x L + 1 := by
        simp [shortcutOddSteps, ho]
      have ho' : (T^[L + shortcutOddSteps x L] x) % 2 = 1 := by rw [← ih]; exact ho
      rw [hodd, S_eq_T_two_of_odd ho']
      have heq : L + 1 + (shortcutOddSteps x L + 1) = (L + shortcutOddSteps x L) + 2 := by omega
      rw [heq, Function.iterate_succ_apply', Function.iterate_succ_apply']
    · have he : (T^[L + shortcutOddSteps x L] x) % 2 = 0 := by rw [← ih]; omega
      have hodd : shortcutOddSteps x (L + 1) = shortcutOddSteps x L := by
        simp [shortcutOddSteps, ho]
      rw [hodd, S_eq_T_of_even he]
      have heq : L + 1 + shortcutOddSteps x L = (L + shortcutOddSteps x L) + 1 := by omega
      rw [heq, Function.iterate_succ_apply']

/-- Exact bit-length walk for shortcut steps in the `11`-regime: `+1` on odd, `-1` on even. -/
theorem bitLen_S_walk_in11 {x : ℕ} (hx : in11Regime x) (L : ℕ) :
    (bitLen (S^[L] x) : ℤ) - (bitLen x : ℤ) =
      (shortcutOddSteps x L : ℤ) - (shortcutEvenSteps x L : ℤ) := by
  induction L with
  | zero => simp [shortcutOddSteps, shortcutEvenSteps]
  | succ L ih =>
    have hcur : in11Regime (S^[L] x) := in11Regime_S_iterate hx L
    have hLcur : 2 ≤ bitLen (S^[L] x) := in11Regime_bitLen_ge_two hcur
    have hsum_prev := shortcutOddSteps_add_even x L
    have hsum_next := shortcutOddSteps_add_even x (L + 1)
    rw [Function.iterate_succ_apply']
    by_cases ho : (S^[L] x) % 2 = 1
    · have hbl := bitLen_S_odd_of_in11 hcur ho
      have hodd : shortcutOddSteps x (L + 1) = shortcutOddSteps x L + 1 := by
        simp [shortcutOddSteps, ho]
      have heven : shortcutEvenSteps x (L + 1) = shortcutEvenSteps x L := by omega
      rw [hbl, hodd, heven]
      push_cast
      linarith
    · have he : (S^[L] x) % 2 = 0 := by omega
      have hbl := bitLen_S_even_of_in11 hcur he
      have hodd : shortcutOddSteps x (L + 1) = shortcutOddSteps x L := by
        simp [shortcutOddSteps, ho]
      have heven : shortcutEvenSteps x (L + 1) = shortcutEvenSteps x L + 1 := by omega
      rw [hbl, hodd, heven]
      have hsub : ((bitLen (S^[L] x) - 1 : ℕ) : ℤ) = (bitLen (S^[L] x) : ℤ) - 1 := by omega
      rw [hsub]
      push_cast
      linarith

/-- Every positive shortcut cycle lies in the `11`-regime and is balanced: `L = 2 * O`
with equal odd and even shortcut steps. -/
theorem shortcutCycle_balanced {x L : ℕ} (hc : IsShortcutCycle x L) :
    in11Regime x ∧ L = 2 * shortcutOddSteps x L ∧ shortcutEvenSteps x L = shortcutOddSteps x L := by
  rcases hc with ⟨hx, hL, hcyc⟩
  have hplain : IsCycle x (L + shortcutOddSteps x L) := by
    refine ⟨hx, by omega, ?_⟩
    rw [← S_iterate_eq_T_iterate, hcyc]
  have hin := cycle_in_11Regime hplain
  have hwalk := bitLen_S_walk_in11 hin L
  rw [hcyc] at hwalk
  have hsum := shortcutOddSteps_add_even x L
  refine ⟨hin, by omega, by omega⟩

theorem exists_odd_index_of_oddSteps_pos {x N : ℕ} (h : 1 ≤ oddSteps x N) :
    ∃ r < N, (T^[r] x) % 2 = 1 := by
  induction N with
  | zero => simp [oddSteps] at h
  | succ N ih =>
    unfold oddSteps at h
    split_ifs at h with ho
    · exact ⟨N, Nat.lt_succ_self N, ho⟩
    · rcases ih (by omega) with ⟨r, hr, hro⟩
      exact ⟨r, by omega, hro⟩

/-- Any plain `T`-cycle `IsCycle x p` contains an odd element `y = T^[r] x` which forms a
shortcut `S`-cycle of length `L` with `3 * L = 2 * p` (so `L = 2 * O` where `p = 3 * O`). -/
theorem exists_shortcutCycle_of_cycle {x p : ℕ} (hc : IsCycle x p) :
    ∃ r < p, ∃ L : ℕ, IsShortcutCycle (T^[r] x) L ∧ 3 * L = 2 * p := by
  have hO := (cycle_period_eq_three_odd hc).2
  rcases exists_odd_index_of_oddSteps_pos hO with ⟨r, hr, hry⟩
  set y := T^[r] x
  have hy_pos : 1 ≤ y := T_iterate_pos hc.1 r
  have hy_cyc : T^[p] y = y := by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hc.2.2]
  -- Define `f k = k + shortcutOddSteps y k`; it steps by 1 or 2 and never skips `p`
  -- because `T^[p - 1] y` must be even (else `T^[p] y = y` would be even).
  have hprev_even : (T^[p - 1] y) % 2 = 0 := by
    by_contra hne
    have ho : (T^[p - 1] y) % 2 = 1 := by omega
    have hev : (T^[p] y) % 2 = 0 := by
      have hp1 : p = (p - 1) + 1 := by have := hc.2.1; omega
      rw [hp1, Function.iterate_succ_apply', T_odd ho]
      exact h_even_of_odd ho
    rw [hy_cyc] at hev
    omega
  -- Prove `∃ L, L + shortcutOddSteps y L = p` by showing `f k` crosses `p` cleanly.
  have hexL : ∃ L : ℕ, L + shortcutOddSteps y L = p := by
    suffices ∀ m : ℕ, m ≤ p → (∃ k, k + shortcutOddSteps y k = m) ∨
        (∃ k, k + shortcutOddSteps y k + 1 = m ∧ (T^[k + shortcutOddSteps y k] y) % 2 = 1) by
      rcases this p le_rfl with ⟨L, hL⟩ | ⟨k, hk, hko⟩
      · exact ⟨L, hL⟩
      · have hkp : k + shortcutOddSteps y k = p - 1 := by omega
        rw [hkp] at hko
        omega
    intro m hm
    induction m with
    | zero => left; exact ⟨0, by simp [shortcutOddSteps]⟩
    | succ m ih =>
      rcases ih (by omega) with ⟨k, hk⟩ | ⟨k, hk, hko⟩
      · by_cases ho : (T^[k + shortcutOddSteps y k] y) % 2 = 1
        · right; exact ⟨k, by omega, ho⟩
        · left
          refine ⟨k + 1, ?_⟩
          have hso : shortcutOddSteps y (k + 1) = shortcutOddSteps y k := by
            have he : (S^[k] y) % 2 ≠ 1 := by rw [S_iterate_eq_T_iterate]; exact ho
            simp [shortcutOddSteps, he]
          omega
      · left
        refine ⟨k + 1, ?_⟩
        have hso : shortcutOddSteps y (k + 1) = shortcutOddSteps y k + 1 := by
          have ho' : (S^[k] y) % 2 = 1 := by rw [S_iterate_eq_T_iterate]; exact hko
          simp [shortcutOddSteps, ho']
        omega
  rcases hexL with ⟨L, hLp⟩
  have hLpos : 1 ≤ L := by
    by_contra h0
    have hLz : L = 0 := by omega
    subst hLz
    simp [shortcutOddSteps] at hLp
    have := hc.2.1
    omega
  have hScyc : S^[L] y = y := by
    rw [S_iterate_eq_T_iterate, hLp, hy_cyc]
  have hsc : IsShortcutCycle y L := ⟨hy_pos, hLpos, hScyc⟩
  have hbal := (shortcutCycle_balanced hsc).2.1
  exact ⟨r, hr, L, hsc, by omega⟩

/-- **Theorem 2 (`thm:walk`, bundled):** Closure and `+2 / -1` bit-length walk in the `11`-regime,
universal entry within `2 * bitLen n - 1` steps, exact walk formula and its algebraic neutral
point `q = 1/3` (plain-step odd share),
and `2:1` cycle balance (`E = 2 * O`, `p = 3 * O`, even balanced shortcut period `2 * O`). -/
theorem theorem2_walk_11_regime :
    (∀ x : ℕ, in11Regime x →
      in11Regime (T x) ∧
      (x % 2 = 1 → bitLen (T x) = bitLen x + 2) ∧
      (x % 2 = 0 → bitLen (T x) = bitLen x - 1)) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ t ≤ 2 * bitLen n - 1, in11Regime (T^[t] n)) ∧
    (∀ x N : ℕ, in11Regime x →
      (bitLen (T^[N] x) : ℤ) - (bitLen x : ℤ) =
        2 * (oddSteps x N : ℤ) - (evenSteps x N : ℤ)) ∧
    ((3 : ℚ) * (1 / 3 : ℚ) - 1 = 0) ∧
    (∀ x p : ℕ, IsCycle x p →
      in11Regime x ∧ evenSteps x p = 2 * oddSteps x p ∧ p = 3 * oddSteps x p) := by
  refine ⟨fun x hx => ⟨in11Regime_T hx, bitLen_T_odd_of_in11 hx, bitLen_T_even_of_in11 hx⟩,
    fun _ hn => universal_entry_11Regime hn,
    fun _ N hx => bitLen_walk_in11 hx N,
    fair_coin_drift_zero,
    fun _ _ hc => ⟨cycle_in_11Regime hc, cycle_even_eq_two_odd hc,
      (cycle_period_eq_three_odd hc).1⟩⟩

end XorCollatz
