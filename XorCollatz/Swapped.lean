/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XorCollatz.Defs
public import XorCollatz.Walk11Regime

import Mathlib.Tactic

/-!
# Theorem 5: Convergence of the Swapped-Order Companion Map

Formalizes Theorem 5 (`thm:swapped`) of the XOR Collatz preprint in pure-kernel Lean 4:

Consider the swapped-order map `Ttilde : ℕ → ℕ`:
- `Ttilde n = n / 2` if `n` is even,
- `Ttilde n = (n ⊕ 2n) + 1` if `n` is odd.

We prove:
1. Along every `Ttilde`-orbit, consecutive odd iterates never increase in bit length:
   if `1 ≤ n` and `t₁ ≤ t₂` with both `Ttilde^[t₁] n` and `Ttilde^[t₂] n` odd, then
   `bitLen (Ttilde^[t₂] n) ≤ bitLen (Ttilde^[t₁] n)`.
2. Every odd integer with `bitLen n ≥ 3` strictly drops in bit length after finitely many steps
   (via the shortcut bit relation `b'_r = b_r ⊕ b_{r+1}` for `r ≥ 1` when `n ≡ 3 (mod 4)`, with `b'_0 = 1`).
3. Every positive integer `n ≥ 1` eventually enters either the cycle `1 → 4 → 2 → 1` or
   the cycle `3 → 6 → 3`.
4. Every positive cycle of `Ttilde` lies in `{1, 4, 2}` or `{3, 6}`.
-/

@[expose] public section

namespace XorCollatz

/-! ## Section 1: Definitions and Basic Properties of `Ttilde` -/

/-- The swapped-order companion map `T̃`: halve even `n`; send odd `n` to `(n ⊕ 2n) + 1`. -/
def Ttilde (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (n ^^^ (2 * n)) + 1

/-- Shortcut form of `T̃`: halve even `n`; send odd `n` to `((n ⊕ 2n) + 1) / 2`. -/
def Stilde (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else ((n ^^^ (2 * n)) + 1) / 2

/-- Membership in the `1 → 4 → 2 → 1` loop of `Ttilde`. -/
def InSwappedLoop1 (n : ℕ) : Prop :=
  n = 1 ∨ n = 4 ∨ n = 2

/-- Membership in the `3 → 6 → 3` loop of `Ttilde`. -/
def InSwappedLoop3 (n : ℕ) : Prop :=
  n = 3 ∨ n = 6

theorem Ttilde_even {n : ℕ} (he : n % 2 = 0) : Ttilde n = n / 2 := by
  unfold Ttilde; simp [he]

theorem Ttilde_odd {n : ℕ} (ho : n % 2 = 1) : Ttilde n = (n ^^^ (2 * n)) + 1 := by
  unfold Ttilde
  have hne : n % 2 ≠ 0 := by omega
  simp [hne]

theorem Stilde_odd {n : ℕ} (ho : n % 2 = 1) : Stilde n = ((n ^^^ (2 * n)) + 1) / 2 := by
  unfold Stilde
  have hne : n % 2 ≠ 0 := by omega
  simp [hne]

theorem Ttilde_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Ttilde n := by
  by_cases he : n % 2 = 0
  · rw [Ttilde_even he]; omega
  · rw [Ttilde_odd (by omega)]; omega

theorem Ttilde_iterate_pos {n : ℕ} (hn : 1 ≤ n) (t : ℕ) : 1 ≤ Ttilde^[t] n := by
  induction t with
  | zero => exact hn
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact Ttilde_pos ih

theorem xor_two_mul_odd_of_odd {n : ℕ} (ho : n % 2 = 1) : (n ^^^ (2 * n)) % 2 = 1 := by
  have hb : (n ^^^ (2 * n)).testBit 0 = true := by
    rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero]
    simp [ho, show (2 * n) % 2 = 0 by omega]
  rw [Nat.testBit_zero] at hb
  simpa using hb

theorem Ttilde_even_of_odd {n : ℕ} (ho : n % 2 = 1) : (Ttilde n) % 2 = 0 := by
  rw [Ttilde_odd ho]
  have := xor_two_mul_odd_of_odd ho
  omega

theorem Ttilde_two_of_odd {n : ℕ} (ho : n % 2 = 1) : Ttilde (Ttilde n) = Stilde n := by
  rw [Ttilde_even (Ttilde_even_of_odd ho), Ttilde_odd ho, Stilde_odd ho]

/-- The two attractor loops of `Ttilde`: `1 → 4 → 2 → 1` and `3 → 6 → 3`. -/
theorem Ttilde_one : Ttilde 1 = 4 := by decide
theorem Ttilde_four : Ttilde 4 = 2 := by decide
theorem Ttilde_two : Ttilde 2 = 1 := by decide
theorem Ttilde_three : Ttilde 3 = 6 := by decide
theorem Ttilde_six : Ttilde 6 = 3 := by decide

theorem Ttilde_iterate_loop1 {x : ℕ} (hx : InSwappedLoop1 x) (t : ℕ) :
    InSwappedLoop1 (Ttilde^[t] x) := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h1 | h4 | h2
    · rw [h1, Ttilde_one]; exact Or.inr (Or.inl rfl)
    · rw [h4, Ttilde_four]; exact Or.inr (Or.inr rfl)
    · rw [h2, Ttilde_two]; exact Or.inl rfl

theorem Ttilde_iterate_loop3 {x : ℕ} (hx : InSwappedLoop3 x) (t : ℕ) :
    InSwappedLoop3 (Ttilde^[t] x) := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h3 | h6
    · rw [h3, Ttilde_three]; exact Or.inr rfl
    · rw [h6, Ttilde_six]; exact Or.inl rfl

theorem Ttilde_iterate_pow_two (m : ℕ) : ∀ k ≤ m, Ttilde^[k] (2 ^ m) = 2 ^ (m - k) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hpow : 2 ^ (m - k) = 2 * 2 ^ (m - (k + 1)) := by
      have heq : m - k = (m - (k + 1)) + 1 := by omega
      conv_lhs => rw [heq, Nat.pow_succ]
      ring
    rw [hpow, Ttilde_even (by omega)]
    omega

theorem Ttilde_iterate_pow_two_odd_eq_one (m t : ℕ) (ho : (Ttilde^[t] (2 ^ m)) % 2 = 1) :
    Ttilde^[t] (2 ^ m) = 1 := by
  by_cases hle : t ≤ m
  · rw [Ttilde_iterate_pow_two m t hle] at ho ⊢
    by_cases heq : m - t = 0
    · rw [heq]; simp
    · have hpow : 2 ^ (m - t) = 2 * 2 ^ (m - t - 1) := by
        have h1 : m - t = (m - t - 1) + 1 := by omega
        conv_lhs => rw [h1, Nat.pow_succ]
        ring
      omega
  · have hsplit : t = (t - m) + m := by omega
    rw [hsplit, Function.iterate_add_apply, Ttilde_iterate_pow_two m m le_rfl, Nat.sub_self,
      pow_zero] at ho ⊢
    have hloop := Ttilde_iterate_loop1 (Or.inl rfl) (t - m)
    rcases hloop with h1 | h4 | h2
    · exact h1
    · rw [h4] at ho; omega
    · rw [h2] at ho; omega

/-! ## Section 2: Odd-Step Bounds and Non-Increasing Odd Bit Lengths -/

/-- For odd `n ≥ 1` with `L = bitLen n`, `2^L ≤ n ⊕ 2n ≤ 2^(L + 1) - 1`, hence
`2^L + 1 ≤ Ttilde n ≤ 2^(L + 1)`. -/
theorem Ttilde_odd_bounds {n : ℕ} (hn : 1 ≤ n) (ho : n % 2 = 1) :
    2 ^ bitLen n ≤ n ^^^ (2 * n) ∧ n ^^^ (2 * n) < 2 ^ (bitLen n + 1) ∧
    2 ^ bitLen n + 1 ≤ Ttilde n ∧ Ttilde n ≤ 2 ^ (bitLen n + 1) := by
  set L := bitLen n
  have hlo : 2 ^ (L - 1) ≤ n := two_pow_pred_bitLen_le hn
  have hhi : n < 2 ^ L := lt_two_pow_bitLen hn
  have hL : 1 ≤ L := bitLen_pos hn
  have hpowL : 2 ^ L = 2 * 2 ^ (L - 1) := by
    have heq : L = (L - 1) + 1 := by omega
    conv_lhs => rw [heq, Nat.pow_succ]
    ring
  have hpowL1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ]; ring
  have h2n_lo : 2 ^ L ≤ 2 * n := by omega
  have h2n_hi : 2 * n < 2 ^ (L + 1) := by omega
  have hm_lt : n ^^^ (2 * n) < 2 ^ (L + 1) := by
    apply lt_two_pow_of_testBit_eq_false
    intro i hi
    rw [Nat.testBit_xor]
    have h1 : n < 2 ^ i := lt_of_lt_of_le (by omega : n < 2 ^ (L + 1))
      (Nat.pow_le_pow_right (by omega) hi)
    have h2 : 2 * n < 2 ^ i := lt_of_lt_of_le h2n_hi (Nat.pow_le_pow_right (by omega) hi)
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]; rfl
  have hm_ge : 2 ^ L ≤ n ^^^ (2 * n) := by
    apply two_pow_le_of_testBit
    rw [Nat.testBit_xor, Nat.testBit_eq_false_of_lt hhi]
    have h2L_pos : 0 < 2 ^ L := Nat.two_pow_pos L
    have hdiv : (2 * n) / 2 ^ L = 1 := by
      have d1 : 1 ≤ (2 * n) / 2 ^ L := (Nat.le_div_iff_mul_le h2L_pos).mpr (by omega)
      have d2 : (2 * n) / 2 ^ L < 2 := (Nat.div_lt_iff_lt_mul h2L_pos).mpr (by omega)
      omega
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
    decide
  rw [Ttilde_odd ho]
  exact ⟨hm_ge, hm_lt, by omega, by omega⟩

/-- Dichotomy for an odd `n ≥ 1` with `L = bitLen n`: either `Ttilde n = 2^(L + 1)`
(sending the orbit directly to `1`), or `bitLen (Ttilde (Ttilde n)) ≤ L`. -/
theorem Ttilde_odd_dichotomy {n : ℕ} (hn : 1 ≤ n) (ho : n % 2 = 1) :
    Ttilde n = 2 ^ (bitLen n + 1) ∨ bitLen (Ttilde (Ttilde n)) ≤ bitLen n := by
  have hb := Ttilde_odd_bounds hn ho
  have hm_odd := xor_two_mul_odd_of_odd ho
  have h2pow_even : 2 ^ (bitLen n + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
  by_cases htop : Ttilde n = 2 ^ (bitLen n + 1)
  · left; exact htop
  · right
    have hlt : Ttilde n < 2 ^ (bitLen n + 1) := by omega
    have hpow : 2 ^ (bitLen n + 1) = 2 * 2 ^ bitLen n := by rw [Nat.pow_succ]; ring
    rw [Ttilde_even (Ttilde_even_of_odd ho)]
    have hpos : 1 ≤ Ttilde n / 2 := by
      have h1 : 1 ≤ 2 ^ bitLen n := Nat.one_le_two_pow
      omega
    exact (bitLen_le_iff hpos).mpr (by omega)

/-- Along every `Ttilde`-orbit, bit length at any odd iterate never exceeds the bit length at
an earlier odd iterate (and is strictly smaller than any earlier even iterate's bit length). -/
theorem swapped_odd_bitLen_bound : ∀ (t : ℕ) (n : ℕ), 1 ≤ n →
    ((Ttilde^[t] n) % 2 = 1 → bitLen (Ttilde^[t] n) ≤ bitLen n) ∧
    (n % 2 = 0 → (Ttilde^[t] n) % 2 = 1 → bitLen (Ttilde^[t] n) < bitLen n) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro n hn
    by_cases he : n % 2 = 0
    · have h2 : 2 ≤ n := by omega
      have h1 : 1 ≤ n / 2 := by omega
      have hL : 2 ≤ bitLen n := (le_bitLen_iff hn (by omega)).mpr (by omega)
      constructor
      · intro hto
        cases t with
        | zero => simp at hto; omega
        | succ s =>
          rw [Function.iterate_succ_apply, Ttilde_even he] at hto ⊢
          have hrec := (ih s (Nat.lt_succ_self s) (n / 2) h1).1 hto
          rw [bitLen_div_two h2] at hrec
          omega
      · intro _ hto
        cases t with
        | zero => simp at hto; omega
        | succ s =>
          rw [Function.iterate_succ_apply, Ttilde_even he] at hto ⊢
          have hrec := (ih s (Nat.lt_succ_self s) (n / 2) h1).1 hto
          rw [bitLen_div_two h2] at hrec
          omega
    · have ho : n % 2 = 1 := by omega
      refine ⟨?_, fun he' => by omega⟩
      intro hto
      match t with
      | 0 => simp
      | 1 =>
        simp only [Function.iterate_one] at hto
        have := Ttilde_even_of_odd ho
        omega
      | s + 2 =>
        rcases Ttilde_odd_dichotomy hn ho with hpow | hle
        · have hstep : Ttilde^[s + 2] n = Ttilde^[s + 1] (2 ^ (bitLen n + 1)) := by
            rw [Function.iterate_succ_apply, hpow]
          rw [hstep] at hto ⊢
          have h1 := Ttilde_iterate_pow_two_odd_eq_one (bitLen n + 1) (s + 1) hto
          rw [h1, bitLen_one]
          exact bitLen_pos hn
        · have hstep : Ttilde^[s + 2] n = Ttilde^[s] (Ttilde (Ttilde n)) := by
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
          rw [hstep] at hto ⊢
          have hpos2 : 1 ≤ Ttilde (Ttilde n) := Ttilde_pos (Ttilde_pos hn)
          have hrec := (ih s (by omega) (Ttilde (Ttilde n)) hpos2).1 hto
          omega

/-- **Theorem 5, Part 1:** Along any `Ttilde`-orbit, consecutive (indeed any) odd iterates
have non-increasing bit lengths. -/
theorem swapped_odd_bitLen_nonincreasing {n t₁ t₂ : ℕ} (hn : 1 ≤ n) (hle : t₁ ≤ t₂)
    (ho₂ : (Ttilde^[t₂] n) % 2 = 1) :
    bitLen (Ttilde^[t₂] n) ≤ bitLen (Ttilde^[t₁] n) := by
  have hsplit : t₂ = (t₂ - t₁) + t₁ := by omega
  rw [hsplit, Function.iterate_add_apply] at ho₂ ⊢
  exact (swapped_odd_bitLen_bound (t₂ - t₁) (Ttilde^[t₁] n) (Ttilde_iterate_pos hn t₁)).1 ho₂

/-! ## Section 3: Exact `𝔽₂` Bit-Difference Shift on `n ≡ 3 (mod 4)` -/

theorem testBit_two_mul_succ (n i : ℕ) : (2 * n).testBit (i + 1) = n.testBit i := by
  rw [Nat.testBit_succ]
  simp

/-- If `n` is odd and `Stilde n` is odd, then `n ≡ 3 (mod 4)`. -/
theorem mod_four_eq_three_of_Stilde_odd {n : ℕ} (ho : n % 2 = 1) (hso : Stilde n % 2 = 1) :
    n % 4 = 3 := by
  rw [Stilde_odd ho] at hso
  have hm4 : (n ^^^ (2 * n)) % 2 ^ 2 = 1 := by
    have hm_odd := xor_two_mul_odd_of_odd ho
    omega
  have hb1 : (n ^^^ (2 * n)).testBit 1 = false := by
    have h := congr_arg (fun z => z.testBit 1) hm4
    simp only [Nat.testBit_mod_two_pow, show (1 : ℕ) < 2 by omega, decide_true,
      Bool.true_and] at h
    exact h
  rw [Nat.testBit_xor] at hb1
  have hb0 : n.testBit 0 = true := by rw [Nat.testBit_zero]; simp [ho]
  have h2nb1 : (2 * n).testBit 1 = true := by
    rw [testBit_two_mul_succ n 0]; exact hb0
  have hnb1 : n.testBit 1 = true := by
    cases h1 : n.testBit 1
    · rw [h1, h2nb1] at hb1; cases hb1
    · rfl
  rw [Nat.testBit_eq_decide_div_mod_eq] at hnb1
  simp only [pow_one, decide_eq_true_eq] at hnb1
  omega

/-- When `n ≡ 3 (mod 4)`, adding `1` to `n ⊕ 2n` produces no carry into bit `2`, so
`(Stilde n).testBit r = xor (n.testBit r) (n.testBit (r + 1))` for every `r ≥ 1`. -/
theorem Stilde_testBit_of_mod_four {n : ℕ} (h4 : n % 4 = 3) (r : ℕ) (hr : 1 ≤ r) :
    (Stilde n).testBit r = xor (n.testBit r) (n.testBit (r + 1)) := by
  have ho : n % 2 = 1 := by omega
  rw [Stilde_odd ho]
  have hm4 : (n ^^^ (2 * n)) % 4 = 1 := by
    have hb0 : (n ^^^ (2 * n)).testBit 0 = true := by
      rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero]
      simp [ho, show (2 * n) % 2 = 0 by omega]
    have hnb1 : n.testBit 1 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp [show n / 2 % 2 = 1 by omega]
    have h2nb1 : (2 * n).testBit 1 = true := by
      rw [testBit_two_mul_succ n 0, Nat.testBit_zero]; simp [ho]
    have hb1 : (n ^^^ (2 * n)).testBit 1 = false := by
      rw [Nat.testBit_xor, hnb1, h2nb1]; rfl
    have hlt : (n ^^^ (2 * n)) % 4 < 4 := Nat.mod_lt _ (by omega)
    have ht0 : ((n ^^^ (2 * n)) % 4).testBit 0 = true := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.testBit_mod_two_pow]; simpa using hb0
    have ht1 : ((n ^^^ (2 * n)) % 4).testBit 1 = false := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.testBit_mod_two_pow]; simpa using hb1
    interval_cases hrem : (n ^^^ (2 * n)) % 4
    · exfalso; exact absurd ht0 (by decide)
    · rfl
    · exfalso; exact absurd ht0 (by decide)
    · exfalso; exact absurd ht1 (by decide)
  set q := (n ^^^ (2 * n)) / 4
  have hmq : n ^^^ (2 * n) = 4 * q + 1 := by
    have := Nat.div_add_mod (n ^^^ (2 * n)) 4
    omega
  have hdiv : ((n ^^^ (2 * n)) + 1) / 2 = 2 * q + 1 := by omega
  rw [hdiv]
  have hlhs : (2 * q + 1).testBit r = q.testBit (r - 1) := by
    have hr1 : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr1]
    rw [Nat.testBit_succ]
    have : (2 * q + 1) / 2 = q := by omega
    rw [this]
  have hrhs : q.testBit (r - 1) = (n ^^^ (2 * n)).testBit (r + 1) := by
    rw [hmq]
    have h1 : (4 * q + 1).testBit (r + 1) = (2 * q).testBit r := by
      rw [Nat.testBit_succ]
      have : (4 * q + 1) / 2 = 2 * q := by omega
      rw [this]
    have h2 : (2 * q).testBit r = q.testBit (r - 1) := by
      have hr1 : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hr1]
      rw [testBit_two_mul_succ]
    rw [h1, h2]
  rw [hlhs, hrhs, Nat.testBit_xor, testBit_two_mul_succ]
  exact Bool.xor_comm _ _

/-- Any odd `n` with `bitLen n ≥ 3` strictly drops in bit length after finitely many `Ttilde`
steps (proven via the `𝔽₂` linear bit-difference relation). -/
theorem swapped_strict_bitLen_drop {n : ℕ} (hn : 1 ≤ n) (ho : n % 2 = 1) (hL : 3 ≤ bitLen n) :
    ∃ t : ℕ, bitLen (Ttilde^[t] n) < bitLen n := by
  by_contra hno
  push Not at hno
  -- Every even-indexed iterate `x k := Ttilde^[2 * k] n` stays odd, has `bitLen = L`,
  -- satisfies `x k % 4 = 3`, and advances via `Stilde`.
  have hinv : ∀ k : ℕ,
      (Ttilde^[2 * k] n) % 2 = 1 ∧
      bitLen (Ttilde^[2 * k] n) = bitLen n ∧
      (Ttilde^[2 * k] n) % 4 = 3 ∧
      Ttilde^[2 * (k + 1)] n = Stilde (Ttilde^[2 * k] n) := by
    -- First prove by induction that `x k` is odd with `bitLen = L`.
    have hbase : ∀ k : ℕ, (Ttilde^[2 * k] n) % 2 = 1 ∧ bitLen (Ttilde^[2 * k] n) = bitLen n := by
      intro k
      induction k with
      | zero => exact ⟨ho, rfl⟩
      | succ k ih =>
        rcases ih with ⟨hko, hkL⟩
        have hkpos : 1 ≤ Ttilde^[2 * k] n := Ttilde_iterate_pos hn (2 * k)
        have hstep2 : Ttilde^[2 * (k + 1)] n = Ttilde (Ttilde (Ttilde^[2 * k] n)) := by
          have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
          rw [this, Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hnotpow : Ttilde (Ttilde^[2 * k] n) ≠ 2 ^ (bitLen (Ttilde^[2 * k] n) + 1) := by
          intro hpow
          have hreach1 : Ttilde^[bitLen n + 2 + 2 * k] n = 1 := by
            have hsplit : bitLen n + 2 + 2 * k = (bitLen n + 1) + (2 * k + 1) := by omega
            have hinner : Ttilde^[2 * k + 1] n = 2 ^ (bitLen n + 1) := by
              rw [Function.iterate_succ_apply', hpow, hkL]
            rw [hsplit, Function.iterate_add_apply, hinner,
              Ttilde_iterate_pow_two (bitLen n + 1) (bitLen n + 1) le_rfl]
            simp
          have hge := hno (bitLen n + 2 + 2 * k)
          rw [hreach1, bitLen_one] at hge
          omega
        rcases Ttilde_odd_dichotomy hkpos hko with hpow | hle
        · exact absurd hpow hnotpow
        · rw [← hstep2, hkL] at hle
          have hge := hno (2 * (k + 1))
          have hbl_eq : bitLen (Ttilde^[2 * (k + 1)] n) = bitLen n := by omega
          have hodd_next : (Ttilde^[2 * (k + 1)] n) % 2 = 1 := by
            by_contra he
            have he0 : (Ttilde^[2 * (k + 1)] n) % 2 = 0 := by omega
            have hnext_pos : 2 ≤ Ttilde^[2 * (k + 1)] n := by
              have h1 : 1 ≤ Ttilde^[2 * (k + 1)] n := Ttilde_iterate_pos hn _
              omega
            have hdrop : bitLen (Ttilde^[2 * (k + 1) + 1] n) = bitLen n - 1 := by
              rw [Function.iterate_succ_apply', Ttilde_even he0, bitLen_div_two hnext_pos, hbl_eq]
            have hge' := hno (2 * (k + 1) + 1)
            omega
          exact ⟨hodd_next, hbl_eq⟩
    intro k
    rcases hbase k with ⟨hko, hkL⟩
    have hstep2 : Ttilde^[2 * (k + 1)] n = Stilde (Ttilde^[2 * k] n) := by
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [this, Function.iterate_succ_apply', Function.iterate_succ_apply', Ttilde_two_of_odd hko]
    have hso : Stilde (Ttilde^[2 * k] n) % 2 = 1 := by
      rw [← hstep2]; exact (hbase (k + 1)).1
    exact ⟨hko, hkL, mod_four_eq_three_of_Stilde_odd hko hso, hstep2⟩
  -- Define `f k r := (Ttilde^[2 * k] n).testBit (r + 1)`.
  let f : ℕ → ℕ → Bool := fun k r => (Ttilde^[2 * k] n).testBit (r + 1)
  have hf_step : ∀ k r : ℕ, f (k + 1) r = xor (f k r) (f k (r + 1)) := by
    intro k r
    dsimp only [f]
    rw [(hinv k).2.2.2]
    exact Stilde_testBit_of_mod_four (hinv k).2.2.1 (r + 1) (by omega)
  have hf_zero : ∀ k : ℕ, f k 0 = true := by
    intro k
    dsimp only [f]
    have h4 := (hinv k).2.2.1
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp [show (Ttilde^[2 * k] n) / 2 % 2 = 1 by omega]
  have hf_one : ∀ k : ℕ, f k 1 = false := by
    intro k
    have hs := hf_step k 0
    rw [hf_zero k, hf_zero (k + 1)] at hs
    cases h1 : f k 1
    · rfl
    · rw [h1] at hs; cases hs
  have hf_false : ∀ r : ℕ, 1 ≤ r → ∀ k : ℕ, f k r = false := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0; exact hf_one
      · intro k
        have hprev := ih (by omega)
        have hs := hf_step k r
        rw [hprev k, hprev (k + 1)] at hs
        cases hval : f k (r + 1)
        · rfl
        · rw [hval] at hs; cases hs
  have htop_false : n.testBit (bitLen n - 1) = false := by
    have h := hf_false (bitLen n - 2) (by omega) 0
    dsimp only [f] at h
    have hidx : bitLen n - 2 + 1 = bitLen n - 1 := by omega
    simpa [hidx] using h
  have htop_true := testBit_top_of_bitLen hn
  rw [htop_false] at htop_true
  cases htop_true

/-! ## Section 4: Global Convergence and Cycle Classification for `Ttilde` -/

/-- **Theorem 5, Part 2:** Every integer `n ≥ 1` eventually enters `{1, 4, 2}` or `{3, 6}`
(equivalently reaches `1` or `3`) under `Ttilde`. -/
theorem swapped_reaches_one_or_three : ∀ n : ℕ, 1 ≤ n →
    ∃ t : ℕ, Ttilde^[t] n = 1 ∨ Ttilde^[t] n = 3 := by
  intro n hn
  induction hL : bitLen n using Nat.strong_induction_on generalizing n with
  | h L ih =>
    by_cases he : n % 2 = 0
    · have h2 : 2 ≤ n := by omega
      have hpos : 1 ≤ Ttilde n := Ttilde_pos hn
      have hlt : bitLen (Ttilde n) < L := by
        rw [Ttilde_even he, bitLen_div_two h2, hL]
        have : 2 ≤ L := by
          rw [← hL]
          exact (le_bitLen_iff hn (by omega)).mpr (by omega)
        omega
      rcases ih (bitLen (Ttilde n)) hlt (Ttilde n) hpos rfl with ⟨t, ht⟩
      exact ⟨t + 1, by simpa [Function.iterate_succ_apply] using ht⟩
    · have ho : n % 2 = 1 := by omega
      by_cases hL1 : L = 1
      · have hhi : n < 2 ^ 1 := by
          have := lt_two_pow_bitLen hn; rw [hL, hL1] at this; exact this
        have hn1 : n = 1 := by omega
        exact ⟨0, Or.inl hn1⟩
      · by_cases hL2 : L = 2
        · have hlo : 2 ^ 1 ≤ n := by
            have := two_pow_pred_bitLen_le hn; rw [hL, hL2] at this; exact this
          have hhi : n < 2 ^ 2 := by
            have := lt_two_pow_bitLen hn; rw [hL, hL2] at this; exact this
          have hn3 : n = 3 := by omega
          exact ⟨0, Or.inr hn3⟩
        · have hL3 : 3 ≤ bitLen n := by
            have := bitLen_pos hn; omega
          rcases swapped_strict_bitLen_drop hn ho hL3 with ⟨t₁, ht₁⟩
          have hpos1 : 1 ≤ Ttilde^[t₁] n := Ttilde_iterate_pos hn t₁
          rcases ih (bitLen (Ttilde^[t₁] n)) (by omega) (Ttilde^[t₁] n) hpos1 rfl with ⟨t₂, ht₂⟩
          exact ⟨t₂ + t₁, by rw [Function.iterate_add_apply]; exact ht₂⟩

/-- Every positive cycle of `Ttilde` lies in `{1, 4, 2}` or `{3, 6}`. -/
theorem swapped_cycle_classification {x p : ℕ} (hx : 1 ≤ x) (hp : 1 ≤ p)
    (hcyc : Ttilde^[p] x = x) : InSwappedLoop1 x ∨ InSwappedLoop3 x := by
  have hmul : ∀ m : ℕ, Ttilde^[m * p] x = x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hcyc]
  rcases swapped_reaches_one_or_three x hx with ⟨t, ht⟩
  have hle : t ≤ t * p := Nat.le_mul_of_pos_right t (by omega)
  have heq : Ttilde^[t * p - t] (Ttilde^[t] x) = x := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
    exact hmul t
  rw [← heq]
  rcases ht with h1 | h3
  · left; rw [h1]; exact Ttilde_iterate_loop1 (Or.inl rfl) _
  · right; rw [h3]; exact Ttilde_iterate_loop3 (Or.inl rfl) _

/-- **Theorem 5 (`thm:swapped`, bundled):** Under `Ttilde`, odd bit lengths never increase along
any orbit, every `n ≥ 1` enters either `1 → 4 → 2 → 1` or `3 → 6 → 3`, and no other positive
cycles exist. -/
theorem theorem5_swapped :
    (∀ n t₁ t₂ : ℕ, 1 ≤ n → t₁ ≤ t₂ → (Ttilde^[t₂] n) % 2 = 1 →
      bitLen (Ttilde^[t₂] n) ≤ bitLen (Ttilde^[t₁] n)) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, InSwappedLoop1 (Ttilde^[t] n) ∨ InSwappedLoop3 (Ttilde^[t] n)) ∧
    (∀ x p : ℕ, 1 ≤ x → 1 ≤ p → Ttilde^[p] x = x → InSwappedLoop1 x ∨ InSwappedLoop3 x) := by
  refine ⟨fun _ _ _ hn hle ho => swapped_odd_bitLen_nonincreasing hn hle ho,
    fun n hn => ?_, fun _ _ hx hp hcyc => swapped_cycle_classification hx hp hcyc⟩
  rcases swapped_reaches_one_or_three n hn with ⟨t, h1 | h3⟩
  · exact ⟨t, Or.inl (Or.inl h1)⟩
  · exact ⟨t, Or.inr (Or.inl h3)⟩

end XorCollatz
