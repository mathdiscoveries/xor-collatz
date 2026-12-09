/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XorCollatz.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi

import Mathlib.Tactic

/-!
# Theorem 1: Exact Carry Identity, Bounds, and Fair-Parity Bijection

Formalizes Theorem 1 (`thm:parity`) of the XOR Collatz preprint in pure-kernel Lean 4:

1. Exact bitwise carry identity for every `n : ℕ`:
   `h n = (n + 1) + 2 * bitDiff (2 * n) (3 * n + 1)` where `bitDiff b a = b &&& (a ^^^ b)`
   (equivalently `b - (a &&& b)` or `(a ||| b) - a`, i.e., `b & ~a` bit by bit).
2. Exact 2-adic valuation lower bound `(n + 1) + 2 ^ (v2 (n + 1) + 1) ≤ h n` for odd `n`,
   yielding the strict bounds `n + 5 ≤ h n ≤ 5 * n + 1` for every odd `n ≥ 1`.
3. Fair-parity bijection: for every `k ≥ 1`, the length-`k` shortcut parity vector `parityVec k n`
   depends only on `n % 2 ^ k` and induces a bijection `ZMod (2 ^ k) ≃ (Fin k → Bool)`
   (as well as `Fin (2 ^ k) ≃ (Fin k → Bool)`).
-/

@[expose] public section

namespace XorCollatz

/-! ## Section 1: Bitwise Difference `b & ~a` and General Carry-XOR Identity -/

/-- Bitwise difference `b & ~a` on natural numbers: bit `i` is `1` iff bit `i` of `b` is `1`
and bit `i` of `a` is `0`. -/
def bitDiff (b a : ℕ) : ℕ :=
  b &&& (a ^^^ b)

theorem testBit_bitDiff (b a i : ℕ) :
    (bitDiff b a).testBit i = (b.testBit i && !(a.testBit i)) := by
  unfold bitDiff
  rw [Nat.testBit_and, Nat.testBit_xor]
  cases b.testBit i <;> cases a.testBit i <;> rfl

theorem xor_div_two (x y : ℕ) : (x ^^^ y) / 2 = (x / 2) ^^^ (y / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_div_two,
    Nat.testBit_div_two]

theorem and_div_two (x y : ℕ) : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two, Nat.testBit_and, Nat.testBit_and, Nat.testBit_div_two,
    Nat.testBit_div_two]

theorem xor_mod_two (x y : ℕ) : (x ^^^ y) % 2 = (x % 2) ^^^ (y % 2) := by
  have hbit : (x ^^^ y).testBit 0 = ((x % 2) ^^^ (y % 2)).testBit 0 := by
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero,
      Nat.testBit_zero, Nat.testBit_zero, Nat.mod_mod, Nat.mod_mod]
  rw [Nat.testBit_zero, Nat.testBit_zero] at hbit
  have hx : x % 2 < 2 := Nat.mod_lt _ (by omega)
  have hy : y % 2 < 2 := Nat.mod_lt _ (by omega)
  have hxy : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases hxm : x % 2 <;> interval_cases hym : y % 2 <;>
    interval_cases hxy' : (x ^^^ y) % 2 <;> simp_all

theorem and_mod_two (x y : ℕ) : (x &&& y) % 2 = (x % 2) &&& (y % 2) := by
  have hbit : (x &&& y).testBit 0 = ((x % 2) &&& (y % 2)).testBit 0 := by
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero,
      Nat.testBit_zero, Nat.testBit_zero, Nat.mod_mod, Nat.mod_mod]
  rw [Nat.testBit_zero, Nat.testBit_zero] at hbit
  have hx : x % 2 < 2 := Nat.mod_lt _ (by omega)
  have hy : y % 2 < 2 := Nat.mod_lt _ (by omega)
  have hxy : (x &&& y) % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases hxm : x % 2 <;> interval_cases hym : y % 2 <;>
    interval_cases hxy' : (x &&& y) % 2 <;> simp_all

/-- Fundamental binary addition identity: `x + y = (x ⊕ y) + 2 * (x & y)`. -/
theorem add_eq_xor_add_two_mul_and (x y : ℕ) :
    x + y = (x ^^^ y) + 2 * (x &&& y) := by
  induction hsum : x + y using Nat.strong_induction_on generalizing x y with
  | h s ih =>
    by_cases h0 : x = 0 ∧ y = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp [← hsum]
    · have hlt : x / 2 + y / 2 < s := by omega
      have hrec := ih (x / 2 + y / 2) hlt (x / 2) (y / 2) rfl
      have hx : x = 2 * (x / 2) + x % 2 := (Nat.div_add_mod x 2).symm
      have hy : y = 2 * (y / 2) + y % 2 := (Nat.div_add_mod y 2).symm
      have hxor : x ^^^ y = 2 * ((x / 2) ^^^ (y / 2)) + ((x % 2) ^^^ (y % 2)) := by
        rw [← xor_div_two, ← xor_mod_two, Nat.div_add_mod]
      have hand : x &&& y = 2 * ((x / 2) &&& (y / 2)) + ((x % 2) &&& (y % 2)) := by
        rw [← and_div_two, ← and_mod_two, Nat.div_add_mod]
      have hbit : x % 2 + y % 2 = ((x % 2) ^^^ (y % 2)) + 2 * ((x % 2) &&& (y % 2)) := by
        have hx2 : x % 2 < 2 := Nat.mod_lt _ (by omega)
        have hy2 : y % 2 < 2 := Nat.mod_lt _ (by omega)
        interval_cases (x % 2) <;> interval_cases (y % 2) <;> decide
      omega

/-- Exact identity `(a ⊕ b) + b = a + 2 * (b & ~a)` for all `a, b : ℕ`. -/
theorem xor_add_eq_add_two_mul_bitDiff (a b : ℕ) :
    (a ^^^ b) + b = a + 2 * bitDiff b a := by
  have h1 := add_eq_xor_add_two_mul_and (a ^^^ b) b
  have h2 : (a ^^^ b) ^^^ b = a := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp [Nat.testBit_xor]
  have h3 : (a ^^^ b) &&& b = bitDiff b a := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_xor, testBit_bitDiff]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  rw [h2, h3] at h1
  exact h1

/-- Exact carry identity for `b ≤ a`: `a ⊕ b = (a - b) + 2 * (b & ~a)`. -/
theorem xor_eq_sub_add_two_mul_bitDiff {a b : ℕ} (hba : b ≤ a) :
    a ^^^ b = (a - b) + 2 * bitDiff b a := by
  have h1 := xor_add_eq_add_two_mul_bitDiff a b
  omega

theorem and_add_bitDiff (b a : ℕ) : (a &&& b) + bitDiff b a = b := by
  have h1 := add_eq_xor_add_two_mul_and (a &&& b) (bitDiff b a)
  have hxor : (a &&& b) ^^^ bitDiff b a = b := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_and, testBit_bitDiff]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hand : (a &&& b) &&& bitDiff b a = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_and, testBit_bitDiff, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  rw [hxor, hand] at h1
  omega

theorem bitDiff_eq_sub_and (b a : ℕ) : bitDiff b a = b - (a &&& b) := by
  have h1 := and_add_bitDiff b a
  omega

theorem add_bitDiff_eq_or (a b : ℕ) : a + bitDiff b a = a ||| b := by
  have h1 := add_eq_xor_add_two_mul_and a (bitDiff b a)
  have hxor : a ^^^ bitDiff b a = a ||| b := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, testBit_bitDiff, Nat.testBit_or]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hand : a &&& bitDiff b a = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, testBit_bitDiff, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  rw [hxor, hand] at h1
  omega

theorem bitDiff_eq_or_sub (b a : ℕ) : bitDiff b a = (a ||| b) - a := by
  have h1 := add_bitDiff_eq_or a b
  omega

theorem bitDiff_le_left (b a : ℕ) : bitDiff b a ≤ b := by
  have h1 := and_add_bitDiff b a
  omega

/-! ## Section 2: Carry Identity and Strict Bounds for `h(n)` -/

/-- Exact carry identity (eq. (3) in Draft 1): `h(n) = (n + 1) + 2 * (2n & ~(3n + 1))`. -/
theorem h_carry_identity (n : ℕ) :
    h n = (n + 1) + 2 * bitDiff (2 * n) (3 * n + 1) := by
  unfold h
  have hle : 2 * n ≤ 3 * n + 1 := by omega
  have h1 := xor_eq_sub_add_two_mul_bitDiff hle
  have hsub : 3 * n + 1 - 2 * n = n + 1 := by omega
  rw [hsub] at h1
  exact h1

/-- Equivalent form using `b - (a &&& b)`: `h(n) = (n + 1) + 2 * (2n - ((3n + 1) & 2n))`. -/
theorem h_carry_identity_sub_and (n : ℕ) :
    h n = (n + 1) + 2 * (2 * n - ((3 * n + 1) &&& (2 * n))) := by
  rw [h_carry_identity, bitDiff_eq_sub_and]

/-- Upper bound `h(n) ≤ 5n + 1` (holds for all `n : ℕ`). -/
theorem h_upper_bound (n : ℕ) : h n ≤ 5 * n + 1 := by
  rw [h_carry_identity]
  have hle := bitDiff_le_left (2 * n) (3 * n + 1)
  omega

/-- The `2`-adic valuation `v₂(m)` for positive `m` (and `0` at `m = 0`). -/
def v2 (m : ℕ) : ℕ :=
  if h0 : m = 0 then 0
  else if m % 2 = 0 then v2 (m / 2) + 1
  else 0
termination_by m
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h0) Nat.one_lt_two

theorem v2_zero : v2 0 = 0 := by
  unfold v2; simp

theorem v2_of_odd {m : ℕ} (hm : m % 2 = 1) : v2 m = 0 := by
  unfold v2
  have hne : m ≠ 0 := by omega
  have hne2 : m % 2 ≠ 0 := by omega
  simp [hne, hne2]

theorem v2_of_even {m : ℕ} (hm : 1 ≤ m) (he : m % 2 = 0) : v2 m = v2 (m / 2) + 1 := by
  conv_lhs => unfold v2
  have hne : m ≠ 0 := by omega
  simp [hne, he]

theorem exists_odd_mul_two_pow_v2 {m : ℕ} (hm : 1 ≤ m) :
    ∃ q : ℕ, m = 2 ^ v2 m * (2 * q + 1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : m % 2 = 0
    · have hhalf : 1 ≤ m / 2 := by omega
      have hlt : m / 2 < m := by omega
      rcases ih (m / 2) hlt hhalf with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [v2_of_even hm he, Nat.pow_succ]
      have hmul : m = 2 * (m / 2) := by omega
      calc m = 2 * (m / 2) := hmul
        _ = 2 * (2 ^ v2 (m / 2) * (2 * q + 1)) := congr_arg (2 * ·) hq
        _ = 2 ^ v2 (m / 2) * 2 * (2 * q + 1) := by ring
    · have ho : m % 2 = 1 := by omega
      refine ⟨m / 2, ?_⟩
      rw [v2_of_odd ho, pow_zero]
      omega

theorem v2_succ_pos_of_odd {n : ℕ} (hn : n % 2 = 1) : 1 ≤ v2 (n + 1) := by
  have he : (n + 1) % 2 = 0 := by omega
  rw [v2_of_even (by omega) he]
  omega

/-- At bit position `v = v₂(n + 1)`, `2n` has bit `1` and `3n + 1` has bit `0`, so
`bitDiff (2 * n) (3 * n + 1)` has bit `v` equal to `1`. -/
theorem testBit_bitDiff_v2_of_odd {n : ℕ} (hn : n % 2 = 1) :
    (bitDiff (2 * n) (3 * n + 1)).testBit (v2 (n + 1)) = true := by
  set v := v2 (n + 1)
  have hv : 1 ≤ v := v2_succ_pos_of_odd hn
  rcases exists_odd_mul_two_pow_v2 (m := n + 1) (by omega) with ⟨q, hq⟩
  have h2v_ge : 2 ≤ 2 ^ v := by
    have : 2 ^ 1 ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hv
    simpa using this
  have h2v_pos : 0 < 2 ^ v := by omega
  have h2n_eq : 2 * n = (2 ^ v - 2) + 2 ^ v * (4 * q + 1) := by
    have hmul : 2 * (n + 1) = 2 ^ v * (4 * q + 2) := by
      calc 2 * (n + 1) = 2 * (2 ^ v * (2 * q + 1)) := by rw [hq]
        _ = 2 ^ v * (4 * q + 2) := by ring
    have hmul2 : 2 ^ v * (4 * q + 2) = 2 ^ v + 2 ^ v * (4 * q + 1) := by ring
    omega
  have h3n_eq : 3 * n + 1 = (2 ^ v - 2) + 2 ^ v * (6 * q + 2) := by
    have hmul : 3 * (n + 1) = 2 ^ v * (6 * q + 3) := by
      calc 3 * (n + 1) = 3 * (2 ^ v * (2 * q + 1)) := by rw [hq]
        _ = 2 ^ v * (6 * q + 3) := by ring
    have hmul2 : 2 ^ v * (6 * q + 3) = 2 ^ v + 2 ^ v * (6 * q + 2) := by ring
    omega
  have hrem : (2 ^ v - 2) / 2 ^ v = 0 := Nat.div_eq_of_lt (by omega)
  have h2n_div : (2 * n) / 2 ^ v = 4 * q + 1 := by
    rw [h2n_eq, Nat.add_mul_div_left _ _ h2v_pos, hrem, zero_add]
  have h3n_div : (3 * n + 1) / 2 ^ v = 6 * q + 2 := by
    rw [h3n_eq, Nat.add_mul_div_left _ _ h2v_pos, hrem, zero_add]
  have hbit2n : (2 * n).testBit v = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, h2n_div]
    have : (4 * q + 1) % 2 = 1 := by omega
    simp [this]
  have hbit3n : (3 * n + 1).testBit v = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq, h3n_div]
    have : (6 * q + 2) % 2 = 0 := by omega
    simp [this]
  rw [testBit_bitDiff, hbit2n, hbit3n]
  rfl

/-- Exact valuation lower bound: `h(n) ≥ (n + 1) + 2^(v₂(n + 1) + 1)` for odd `n`. -/
theorem h_lower_bound_v2 {n : ℕ} (hn : n % 2 = 1) :
    (n + 1) + 2 ^ (v2 (n + 1) + 1) ≤ h n := by
  rw [h_carry_identity]
  have hge : 2 ^ v2 (n + 1) ≤ bitDiff (2 * n) (3 * n + 1) :=
    two_pow_le_of_testBit (testBit_bitDiff_v2_of_odd hn)
  rw [Nat.pow_succ]
  omega

/-- Strict lower bound `n + 5 ≤ h(n)` for every odd `n ≥ 1`. -/
theorem h_lower_bound {n : ℕ} (hn : n % 2 = 1) : n + 5 ≤ h n := by
  have hv : 1 ≤ v2 (n + 1) := v2_succ_pos_of_odd hn
  have hpow : 2 ^ 2 ≤ 2 ^ (v2 (n + 1) + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlb := h_lower_bound_v2 hn
  omega

/-- Combined strict bounds `n + 5 ≤ h(n) ≤ 5n + 1` for every odd `n ≥ 1`. -/
theorem h_bounds {n : ℕ} (hn : n % 2 = 1) : n + 5 ≤ h n ∧ h n ≤ 5 * n + 1 :=
  ⟨h_lower_bound hn, h_upper_bound n⟩

/-! ## Section 3: Fair-Parity Bijection (`P_k : ZMod (2^k) ≃ (Fin k → Bool)`) -/

/-- The length-`k` shortcut parity vector `P_k(n) ∈ Bool^k`, where coordinate `i` records
whether `S^[i] n` is odd. -/
def parityVec (k n : ℕ) : Fin k → Bool :=
  fun i => decide ((S^[i.val] n) % 2 = 1)

theorem xor_mod_two_pow (a b k : ℕ) :
    (a ^^^ b) % 2 ^ k = (a % 2 ^ k) ^^^ (b % 2 ^ k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_xor,
    Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < k <;> simp [hi]

theorem div_two_mod_two_pow (a k : ℕ) (hk : 1 ≤ k) :
    (a / 2) % 2 ^ (k - 1) = (a % 2 ^ k) / 2 := by
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have heq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [heq, Nat.pow_succ]
    ring
  rw [hpow]
  have h1 : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
  have h2 : a / 2 = 2 ^ (k - 1) * ((a / 2) / 2 ^ (k - 1)) + (a / 2) % 2 ^ (k - 1) :=
    (Nat.div_add_mod (a / 2) (2 ^ (k - 1))).symm
  have hlt : 2 * ((a / 2) % 2 ^ (k - 1)) + a % 2 < 2 * 2 ^ (k - 1) := by
    have hm1 : (a / 2) % 2 ^ (k - 1) < 2 ^ (k - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hm2 : a % 2 < 2 := Nat.mod_lt _ (by omega)
    omega
  have hmod : a % (2 * 2 ^ (k - 1)) = 2 * ((a / 2) % 2 ^ (k - 1)) + a % 2 := by
    have hsplit : a = 2 * 2 ^ (k - 1) * ((a / 2) / 2 ^ (k - 1)) +
        (2 * ((a / 2) % 2 ^ (k - 1)) + a % 2) := by
      calc a = 2 * (a / 2) + a % 2 := h1
        _ = 2 * (2 ^ (k - 1) * ((a / 2) / 2 ^ (k - 1)) + (a / 2) % 2 ^ (k - 1)) + a % 2 := by
          rw [← h2]
        _ = 2 * 2 ^ (k - 1) * ((a / 2) / 2 ^ (k - 1)) +
            (2 * ((a / 2) % 2 ^ (k - 1)) + a % 2) := by ring
    conv_lhs => rw [hsplit]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hmod]
  omega

/-- Congruence preservation of `S`: `n ≡ m (mod 2^k)` implies `S n ≡ S m (mod 2^(k - 1))`
for `k ≥ 2`. -/
theorem S_mod_congr {k n m : ℕ} (hk : 2 ≤ k) (hnm : n % 2 ^ k = m % 2 ^ k) :
    S n % 2 ^ (k - 1) = S m % 2 ^ (k - 1) := by
  have hdvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  have hpar : n % 2 = m % 2 := by
    have h1 := Nat.mod_mod_of_dvd n hdvd
    have h2 := Nat.mod_mod_of_dvd m hdvd
    omega
  by_cases he : n % 2 = 0
  · have hem : m % 2 = 0 := by omega
    rw [S_even he, S_even hem, div_two_mod_two_pow n k (by omega),
      div_two_mod_two_pow m k (by omega), hnm]
  · have hon : n % 2 = 1 := by omega
    have hom : m % 2 = 1 := by omega
    rw [S_odd hon, S_odd hom, div_two_mod_two_pow (h n) k (by omega),
      div_two_mod_two_pow (h m) k (by omega)]
    have hh : h n % 2 ^ k = h m % 2 ^ k := by
      unfold h
      rw [xor_mod_two_pow, xor_mod_two_pow]
      have h3 : (3 * n + 1) % 2 ^ k = (3 * m + 1) % 2 ^ k := by
        rw [Nat.add_mod, Nat.mul_mod, hnm, ← Nat.mul_mod, ← Nat.add_mod]
      have h2 : (2 * n) % 2 ^ k = (2 * m) % 2 ^ k := by
        rw [Nat.mul_mod, hnm, ← Nat.mul_mod]
      rw [h3, h2]
    rw [hh]

/-- Iterated congruence: `S^[r] n % 2^(k - r)` depends only on `n % 2^k` for `r < k`. -/
theorem S_iterate_mod_congr {k r n m : ℕ} (hr : r < k) (hnm : n % 2 ^ k = m % 2 ^ k) :
    S^[r] n % 2 ^ (k - r) = S^[r] m % 2 ^ (k - r) := by
  induction r with
  | zero => simpa using hnm
  | succ r ih =>
    have hr' : r < k := by omega
    have hprev := ih hr'
    have hstep := S_mod_congr (k := k - r) (by omega) hprev
    have hsub : k - r - 1 = k - (r + 1) := by omega
    rw [hsub] at hstep
    simpa [Function.iterate_succ_apply'] using hstep

/-- `parityVec k n` depends only on `n mod 2^k`. -/
theorem parityVec_mod_eq {k n m : ℕ} (hnm : n % 2 ^ k = m % 2 ^ k) :
    parityVec k n = parityVec k m := by
  funext i
  unfold parityVec
  have hcongr := S_iterate_mod_congr i.isLt hnm
  have hdvd : 2 ∣ 2 ^ (k - i.val) := dvd_pow_self 2 (by omega)
  have h1 := Nat.mod_mod_of_dvd (S^[i.val] n) hdvd
  have h2 := Nat.mod_mod_of_dvd (S^[i.val] m) hdvd
  have heq : (S^[i.val] n) % 2 = (S^[i.val] m) % 2 := by omega
  simp [heq]

theorem testBit_add_two_pow_of_lt {a j i : ℕ} (hi : i < j) :
    (a + 2 ^ j).testBit i = a.testBit i := by
  have hmod : (a + 2 ^ j) % 2 ^ j = a % 2 ^ j := by
    rw [Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]
  have h := congr_arg (fun z => z.testBit i) hmod
  simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and] at h
  exact h

theorem testBit_add_two_pow_self (a j : ℕ) :
    (a + 2 ^ j).testBit j = !(a.testBit j) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hdiv : (a + 2 ^ j) / 2 ^ j = a / 2 ^ j + 1 := by
    rw [Nat.add_div_right _ hpos]
  rw [hdiv]
  set q := a / 2 ^ j
  by_cases h1 : q % 2 = 1
  · have h2 : (q + 1) % 2 = 0 := by omega
    simp [h1, h2]
  · have h2 : (q + 1) % 2 = 1 := by omega
    simp [h1, h2]

/-- Key bit-flip lemma (eq. (4) in Draft 1): for `k ≥ 2`,
`S(n + 2^(k - 1)) ≡ S(n) + 2^(k - 2) (mod 2^(k - 1))`. -/
theorem S_add_pow_two_mod {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    S (n + 2 ^ (k - 1)) % 2 ^ (k - 1) = (S n + 2 ^ (k - 2)) % 2 ^ (k - 1) := by
  have hpow_even : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    have heq : k - 1 = (k - 2) + 1 := by omega
    conv_lhs => rw [heq, Nat.pow_succ]
    ring
  have hpow_k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have heq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [heq, Nat.pow_succ]
    ring
  have hpar : (n + 2 ^ (k - 1)) % 2 = n % 2 := by omega
  by_cases he : n % 2 = 0
  · have he' : (n + 2 ^ (k - 1)) % 2 = 0 := by omega
    rw [S_even he', S_even he]
    have hdiv : (n + 2 ^ (k - 1)) / 2 = n / 2 + 2 ^ (k - 2) := by omega
    rw [hdiv]
  · have ho : n % 2 = 1 := by omega
    have ho' : (n + 2 ^ (k - 1)) % 2 = 1 := by omega
    rw [S_odd ho', S_odd ho]
    have hh_mod : h (n + 2 ^ (k - 1)) % 2 ^ k = (h n + 2 ^ (k - 1)) % 2 ^ k := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hi : i < k
      · simp only [hi, decide_true, Bool.true_and]
        unfold h
        have h3_mod : (3 * (n + 2 ^ (k - 1)) + 1) % 2 ^ k =
            (3 * n + 1 + 2 ^ (k - 1)) % 2 ^ k := by
          have heq : 3 * (n + 2 ^ (k - 1)) + 1 = (3 * n + 1 + 2 ^ (k - 1)) + 2 ^ k := by omega
          rw [heq, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]
        have h2_mod : (2 * (n + 2 ^ (k - 1))) % 2 ^ k = (2 * n) % 2 ^ k := by
          have heq : 2 * (n + 2 ^ (k - 1)) = 2 * n + 2 ^ k := by omega
          rw [heq, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]
        have h3_bit : (3 * (n + 2 ^ (k - 1)) + 1).testBit i =
            (3 * n + 1 + 2 ^ (k - 1)).testBit i := by
          have h := congr_arg (fun z => z.testBit i) h3_mod
          simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and] at h
          exact h
        have h2_bit : (2 * (n + 2 ^ (k - 1))).testBit i = (2 * n).testBit i := by
          have h := congr_arg (fun z => z.testBit i) h2_mod
          simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and] at h
          exact h
        rw [Nat.testBit_xor, h3_bit, h2_bit]
        by_cases hilt : i < k - 1
        · rw [testBit_add_two_pow_of_lt hilt, testBit_add_two_pow_of_lt hilt, Nat.testBit_xor]
        · have hieq : i = k - 1 := by omega
          subst hieq
          rw [testBit_add_two_pow_self, testBit_add_two_pow_self, Nat.testBit_xor]
          cases (3 * n + 1).testBit (k - 1) <;> cases (2 * n).testBit (k - 1) <;> rfl
      · simp [hi]
    rw [div_two_mod_two_pow (h (n + 2 ^ (k - 1))) k (by omega), hh_mod,
      ← div_two_mod_two_pow (h n + 2 ^ (k - 1)) k (by omega)]
    have hdiv : (h n + 2 ^ (k - 1)) / 2 = h n / 2 + 2 ^ (k - 2) := by omega
    rw [hdiv]

/-- Injectivity of `parityVec k` on residues modulo `2^k`. -/
theorem parityVec_inj_mod : ∀ (k : ℕ), 1 ≤ k →
    ∀ {n m : ℕ}, n < 2 ^ k → m < 2 ^ k → parityVec k n = parityVec k m → n = m := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro n m hn hm heq
    by_cases hk0 : k = 0
    · subst hk0
      have h0 := congr_fun heq ⟨0, by omega⟩
      unfold parityVec at h0
      simp only [Function.iterate_zero, id_eq] at h0
      have hnm : n % 2 = m % 2 := by
        by_cases hn1 : n % 2 = 1 <;> by_cases hm1 : m % 2 = 1 <;> simp [hn1, hm1] at h0 <;> omega
      omega
    · have hk1 : 1 ≤ k := by omega
      have htrunc : parityVec k n = parityVec k m := by
        funext i
        exact congr_fun heq ⟨i.val, by omega⟩
      have hmod_eq : n % 2 ^ k = m % 2 ^ k := by
        apply ih hk1 (Nat.mod_lt n (Nat.two_pow_pos k)) (Nat.mod_lt m (Nat.two_pow_pos k))
        rw [parityVec_mod_eq (Nat.mod_mod n (2 ^ k)),
          parityVec_mod_eq (Nat.mod_mod m (2 ^ k))]
        exact htrunc
      have hshift : parityVec k (S n) = parityVec k (S m) := by
        funext i
        have hstep := congr_fun heq ⟨i.val + 1, by omega⟩
        unfold parityVec at hstep ⊢
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at hstep
        exact hstep
      have hS_mod : S n % 2 ^ k = S m % 2 ^ k := by
        apply ih hk1 (Nat.mod_lt (S n) (Nat.two_pow_pos k)) (Nat.mod_lt (S m) (Nat.two_pow_pos k))
        rw [parityVec_mod_eq (Nat.mod_mod (S n) (2 ^ k)),
          parityVec_mod_eq (Nat.mod_mod (S m) (2 ^ k))]
        exact hshift
      by_contra hne
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; ring
      have hpow_prev : 2 ^ k = 2 * 2 ^ (k - 1) := by
        have heq_k : k = (k - 1) + 1 := by omega
        conv_lhs => rw [heq_k, Nat.pow_succ]
        ring
      have hpos : 0 < 2 ^ (k - 1) := Nat.two_pow_pos (k - 1)
      have hcases : m = n + 2 ^ k ∨ n = m + 2 ^ k := by
        have hn_split := (Nat.div_add_mod n (2 ^ k)).symm
        have hm_split := (Nat.div_add_mod m (2 ^ k)).symm
        have hndiv : n / 2 ^ k < 2 := by
          have := Nat.two_pow_pos k
          exact (Nat.div_lt_iff_lt_mul this).mpr (by omega)
        have hmdiv : m / 2 ^ k < 2 := by
          have := Nat.two_pow_pos k
          exact (Nat.div_lt_iff_lt_mul this).mpr (by omega)
        interval_cases hnq : n / 2 ^ k <;> interval_cases hmq : m / 2 ^ k <;> omega
      rcases hcases with rfl | rfl
      · have hflip := S_add_pow_two_mod (k := k + 1) (by omega) n
        simp only [Nat.add_sub_cancel, show k + 1 - 2 = k - 1 by omega] at hflip
        rw [← hS_mod] at hflip
        have hlt : S n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
        have hcontra : (S n % 2 ^ k + 2 ^ (k - 1)) % 2 ^ k = S n % 2 ^ k := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← hflip]
        have hlt1 : S n % 2 ^ k < 2 ^ (k - 1) ∨ 2 ^ (k - 1) ≤ S n % 2 ^ k := lt_or_ge _ _
        rcases hlt1 with h1 | h1
        · have : (S n % 2 ^ k + 2 ^ (k - 1)) % 2 ^ k = S n % 2 ^ k + 2 ^ (k - 1) :=
            Nat.mod_eq_of_lt (by omega)
          omega
        · have : (S n % 2 ^ k + 2 ^ (k - 1)) % 2 ^ k = S n % 2 ^ k - 2 ^ (k - 1) := by
            have heq' : S n % 2 ^ k + 2 ^ (k - 1) = (S n % 2 ^ k - 2 ^ (k - 1)) + 2 ^ k := by omega
            rw [heq', Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          omega
      · have hflip := S_add_pow_two_mod (k := k + 1) (by omega) m
        simp only [Nat.add_sub_cancel, show k + 1 - 2 = k - 1 by omega] at hflip
        rw [hS_mod] at hflip
        have hlt : S m % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
        have hcontra : (S m % 2 ^ k + 2 ^ (k - 1)) % 2 ^ k = S m % 2 ^ k := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← hflip]
        have hlt1 : S m % 2 ^ k < 2 ^ (k - 1) ∨ 2 ^ (k - 1) ≤ S m % 2 ^ k := lt_or_ge _ _
        rcases hlt1 with h1 | h1
        · have : (S m % 2 ^ k + 2 ^ (k - 1)) % 2 ^ k = S m % 2 ^ k + 2 ^ (k - 1) :=
            Nat.mod_eq_of_lt (by omega)
          omega
        · have : (S m % 2 ^ k + 2 ^ (k - 1)) % 2 ^ k = S m % 2 ^ k - 2 ^ (k - 1) := by
            have heq' : S m % 2 ^ k + 2 ^ (k - 1) = (S m % 2 ^ k - 2 ^ (k - 1)) + 2 ^ k := by omega
            rw [heq', Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          omega

/-- Bijectivity of `parityVec k` as a map `Fin (2^k) → (Fin k → Bool)` for all `k ≥ 1`. -/
theorem parityVec_bijective_fin {k : ℕ} (hk : 1 ≤ k) :
    Function.Bijective (fun r : Fin (2 ^ k) => parityVec k r.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro a b hab
    exact Fin.ext (parityVec_inj_mod k hk a.isLt b.isLt hab)
  · simp [Fintype.card_fin, Fintype.card_pi, Fintype.card_bool]

/-- The induced parity-vector map on `ZMod (2^k)`. -/
def parityVecZMod (k : ℕ) (z : ZMod (2 ^ k)) : Fin k → Bool :=
  parityVec k z.val

theorem parityVecZMod_natCast (k n : ℕ) :
    parityVecZMod k (n : ZMod (2 ^ k)) = parityVec k n := by
  unfold parityVecZMod
  rw [ZMod.val_natCast]
  exact parityVec_mod_eq (Nat.mod_mod n (2 ^ k))

/-- Bijectivity of `parityVecZMod k : ZMod (2^k) → (Fin k → Bool)` for all `k ≥ 1`. -/
theorem parityVec_bijective_zmod {k : ℕ} (hk : 1 ≤ k) :
    Function.Bijective (parityVecZMod k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro a b hab
    have hval := parityVec_inj_mod k hk a.val_lt b.val_lt hab
    exact ZMod.val_injective (2 ^ k) hval
  · simp [ZMod.card, Fintype.card_pi, Fintype.card_bool]

/-- Equivalence `ZMod (2^k) ≃ (Fin k → Bool)` induced by the opening `k` shortcut parities. -/
noncomputable def parityVecEquiv {k : ℕ} (hk : 1 ≤ k) : ZMod (2 ^ k) ≃ (Fin k → Bool) :=
  Equiv.ofBijective (parityVecZMod k) (parityVec_bijective_zmod hk)

/-- **Theorem 1 (`thm:parity`, bundled):** For every odd `n ≥ 1`, `h(n)` is even, satisfies the
exact carry identity `h(n) = (n + 1) + 2 * bitDiff (2n) (3n + 1)` and strict bounds
`n + 5 ≤ h(n) ≤ 5n + 1`; and for every `k ≥ 1`, `parityVec k` depends only on `n mod 2^k` and
induces a bijection `ZMod (2^k) → (Fin k → Bool)`. -/
theorem theorem1_parity_and_carry :
    (∀ n : ℕ, n % 2 = 1 →
      h n % 2 = 0 ∧
      h n = (n + 1) + 2 * bitDiff (2 * n) (3 * n + 1) ∧
      n + 5 ≤ h n ∧ h n ≤ 5 * n + 1) ∧
    (∀ k : ℕ, 1 ≤ k →
      (∀ n m : ℕ, n % 2 ^ k = m % 2 ^ k → parityVec k n = parityVec k m) ∧
      Function.Bijective (parityVecZMod k)) := by
  refine ⟨fun n hn => ⟨h_even_of_odd hn, h_carry_identity n, h_lower_bound hn, h_upper_bound n⟩,
    fun k hk => ⟨fun _ _ hnm => parityVec_mod_eq hnm, parityVec_bijective_zmod hk⟩⟩

end XorCollatz
