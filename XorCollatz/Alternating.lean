/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XorCollatz.Defs
public import XorCollatz.Walk11Regime
public import XorCollatz.Mersenne
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic

/-!
# Theorem 4: Alternating-Bit Climb and Hidden `𝔽₂[x]` Dynamics

Formalizes Theorem 4 (`thm:alternating`) of the XOR Collatz preprint in pure-kernel Lean 4:

1. Alternating starts `A k = (4^k - 1) / 3` (binary `1010...101₂` with `k` ones and `2k - 1` bits).
2. Base-16 embedding `Phi P = 6 * eval16 P` for `P : Polynomial (ZMod 2)` and polynomials
   `D k` satisfying `X * D k = (X + 1)^k + 1` in `(ZMod 2)[X]`.
3. **Step 1 (Tail-stripping identity):** For all `a ≥ 0` and `r ≥ 1`,
   `S^[2] (a * 4^r + A r) = g (h a) * 4^(r - 1) + A (r - 1)` where `g b = ((3b + 2) ⊕ 2b) ⊕ 1`,
   with both shortcut steps odd (4 plain steps).
4. **Step 2 (Base-16 nibble reduction):** `g (h (Phi P)) = Phi ((X + 1) * P + 1)` for every
   `P : Polynomial (ZMod 2)`.
5. **Part 1:** `T^[4 * k] (A k) = S^[2 * k] (A k) = Phi (D k) = 6 * eval16 (D k)` for every `k ≥ 1`.
6. **Part 2:** For every power of two `k = 2^j` (`j ≥ 1`), the orbit of `A k`:
   - attains its strict global maximum `3 * 2^(4k - 2)` at plain step `4k - 1`,
   - reaches `3` in exactly `8k - 3` plain steps (never hitting `3` earlier),
   - satisfies the exact peak-to-square ratio `(3 * 2^(4k - 2)) / A_k^2 = (27/4) / (1 - 2^(-2k))^2`,
     which tends to `27/4 = 6.75` as `j → ∞` (the ratio formula itself is an algebraic identity
     valid for every `k ≥ 1`; this file proves that its numerator is the strict orbit maximum
     for `k = 2^j`, `j ≥ 1`, and makes no claim about whether it is the orbit maximum for any
     other `k`).
   - In the case `j = 0` (`k = 1`), `A 1 = 1 → 6 → 3` reaches `3` in `2` steps rather than
     `8k - 3 = 5`, and its maximum through this first hit of `3` is `6`; the orbit then cycles
     `3 → 12 → 6 → 3`, so `12 = 3 * 2^(4k - 2)` is also its global maximum, attained at step `3`
     but not strictly (it recurs on the cycle); this `k = 1` global-maximum fact is a direct
     computation recorded here, not part of any theorem statement.
-/

@[expose] public section

namespace XorCollatz

open Polynomial

/-! ## Section 1: Disjoint-Range XOR Splitting -/

theorem xor_lt_two_pow {m u v : ℕ} (hu : u < 2 ^ m) (hv : v < 2 ^ m) :
    u ^^^ v < 2 ^ m := by
  apply lt_two_pow_of_testBit_eq_false
  intro i hi
  rw [Nat.testBit_xor]
  have hu' : u < 2 ^ i := lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) hi)
  have hv' : v < 2 ^ i := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hi)
  rw [Nat.testBit_eq_false_of_lt hu', Nat.testBit_eq_false_of_lt hv']
  rfl

theorem testBit_add_mul_two_pow_lt {m u U i : ℕ} (hi : i < m) :
    (u + U * 2 ^ m).testBit i = u.testBit i := by
  have hmod : (u + U * 2 ^ m) % 2 ^ m = u % 2 ^ m := Nat.add_mul_mod_self_right u U (2 ^ m)
  have h := congr_arg (fun z => z.testBit i) hmod
  simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and] at h
  exact h

theorem testBit_add_mul_two_pow_ge {m u U i : ℕ} (hu : u < 2 ^ m) (hi : m ≤ i) :
    (u + U * 2 ^ m).testBit i = U.testBit (i - m) := by
  have hsplit : i = m + (i - m) := by omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  conv_lhs => rw [hsplit, pow_add]
  rw [← Nat.div_div_eq_div_mul]
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hdiv : (u + U * 2 ^ m) / 2 ^ m = U := by
    rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hu, zero_add]
  rw [hdiv]

/-- Disjoint bit-range XOR splitting: for `u, v < 2^m`,
`(u + U * 2^m) ⊕ (v + V * 2^m) = (u ⊕ v) + (U ⊕ V) * 2^m`. -/
theorem xor_add_mul_two_pow {m u v : ℕ} (hu : u < 2 ^ m) (hv : v < 2 ^ m) (U V : ℕ) :
    (u + U * 2 ^ m) ^^^ (v + V * 2 ^ m) = (u ^^^ v) + (U ^^^ V) * 2 ^ m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hi : i < m
  · rw [testBit_add_mul_two_pow_lt hi, testBit_add_mul_two_pow_lt hi,
      testBit_add_mul_two_pow_lt hi, Nat.testBit_xor]
  · have hge : m ≤ i := by omega
    have huv : u ^^^ v < 2 ^ m := xor_lt_two_pow hu hv
    rw [testBit_add_mul_two_pow_ge hu hge, testBit_add_mul_two_pow_ge hv hge,
      testBit_add_mul_two_pow_ge huv hge, Nat.testBit_xor]

theorem two_mul_xor_two_mul (u v : ℕ) : (2 * u) ^^^ (2 * v) = 2 * (u ^^^ v) := by
  have h := xor_add_mul_two_pow (m := 1) (u := 0) (v := 0) (by omega) (by omega) u v
  simpa [mul_comm] using h

theorem two_mul_xor_one (b : ℕ) : (2 * b) ^^^ 1 = 2 * b + 1 := by
  have h := xor_add_mul_two_pow (m := 1) (u := 0) (v := 1) (by omega) (by omega) b 0
  have h' : (b * 2) ^^^ 1 = 1 + b * 2 := by simpa using h
  rw [mul_comm, add_comm] at h'
  exact h'

/-! ## Section 2: Alternating Starts `A k = (4^k - 1) / 3` and Tail-Stripping Identity -/

/-- Alternating-bit start `A k = (4^k - 1) / 3` (binary `1010...101₂` with `k` ones). -/
def A (k : ℕ) : ℕ :=
  (4 ^ k - 1) / 3

/-- Auxiliary map `g(b) = ((3b + 2) ⊕ 2b) ⊕ 1` appearing in the two-shortcut tail strip. -/
def g (b : ℕ) : ℕ :=
  ((3 * b + 2) ^^^ (2 * b)) ^^^ 1

theorem A_zero : A 0 = 0 := by decide
theorem A_one : A 1 = 1 := by decide
theorem A_two : A 2 = 5 := by decide

theorem three_dvd_four_pow_sub_one (k : ℕ) : 3 ∣ 4 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    refine ⟨4 * q + 1, ?_⟩
    rw [Nat.pow_succ]
    omega

theorem three_mul_A_add_one (k : ℕ) : 3 * A k + 1 = 4 ^ k := by
  unfold A
  have hdvd := three_dvd_four_pow_sub_one k
  have hmul : 3 * ((4 ^ k - 1) / 3) = 4 ^ k - 1 := Nat.mul_div_cancel' hdvd
  have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
  omega

theorem A_succ (r : ℕ) : A (r + 1) = 4 ^ r + A r := by
  have h1 := three_mul_A_add_one (r + 1)
  have h2 := three_mul_A_add_one r
  rw [Nat.pow_succ] at h1
  omega

theorem A_odd {r : ℕ} (hr : 1 ≤ r) : A r % 2 = 1 := by
  have h1 := three_mul_A_add_one r
  have h4even : 4 ^ r % 2 = 0 := by
    have heq : r = (r - 1) + 1 := by omega
    conv_lhs => rw [heq, Nat.pow_succ]
    omega
  omega

theorem two_mul_A_lt_four_pow (r : ℕ) : 2 * A r < 4 ^ r := by
  have h1 := three_mul_A_add_one r
  omega

theorem A_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ A k := by
  have h1 := three_mul_A_add_one k
  have h4 : 4 ≤ 4 ^ k := by
    have : 4 ^ 1 ≤ 4 ^ k := Nat.pow_le_pow_right (by omega) hk
    simpa using this
  omega

theorem four_pow_eq_two_pow (r : ℕ) : 4 ^ r = 2 ^ (2 * r) := by
  have h : (4 : ℕ) = 2 ^ 2 := by decide
  rw [h, ← pow_mul]

theorem bitLen_A {k : ℕ} (hk : 1 ≤ k) : bitLen (A k) = 2 * k - 1 := by
  have hpos : 1 ≤ A k := A_pos hk
  rw [bitLen_eq_iff hpos]
  have h3 := three_mul_A_add_one k
  have hpow1 : 4 ^ k = 2 * 2 ^ (2 * k - 1) := by
    rw [four_pow_eq_two_pow]
    have heq : 2 * k = (2 * k - 1) + 1 := by omega
    conv_lhs => rw [heq, Nat.pow_succ]
    ring
  have hpow2 : 4 ^ k = 4 * 2 ^ (2 * k - 2) := by
    rw [four_pow_eq_two_pow]
    have heq : 2 * k = (2 * k - 2) + 2 := by omega
    conv_lhs => rw [heq, Nat.pow_succ, Nat.pow_succ]
    ring
  have hsub : 2 * k - 1 - 1 = 2 * k - 2 := by omega
  have h2ge : 1 ≤ 2 ^ (2 * k - 2) := Nat.one_le_two_pow
  refine ⟨by omega, ?_, ?_⟩
  · rw [hsub]; omega
  · omega

/-- **Step 1 (Tail-stripping identity, eq. (5) in Draft 1):** For all `a ≥ 0` and `r ≥ 1`,
letting `x = a * 4^r + A r`:
- `x` and `S x` are both odd,
- `h x = h a * 4^r + 2 * A r`,
- `T^[2] x = S x` and `T^[3] x = 2 * (g (h a) * 4^(r - 1) + A (r - 1))`,
- `T^[4] x = S^[2] x = g (h a) * 4^(r - 1) + A (r - 1)`. -/
theorem tail_strip (a : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    let x := a * 4 ^ r + A r
    x % 2 = 1 ∧
    (S x) % 2 = 1 ∧
    h x = h a * 4 ^ r + 2 * A r ∧
    T^[2] x = S x ∧
    T^[3] x = 2 * (g (h a) * 4 ^ (r - 1) + A (r - 1)) ∧
    T^[4] x = g (h a) * 4 ^ (r - 1) + A (r - 1) ∧
    S^[2] x = g (h a) * 4 ^ (r - 1) + A (r - 1) := by
  dsimp only
  set x := a * 4 ^ r + A r
  have h4r_even : 4 ^ r % 2 = 0 := by
    have heq : r = (r - 1) + 1 := by omega
    conv_lhs => rw [heq, Nat.pow_succ]
    omega
  have hx_odd : x % 2 = 1 := by
    have hAr := A_odd hr
    have ha4 : (a * 4 ^ r) % 2 = 0 := by rw [Nat.mul_mod, h4r_even]; simp
    dsimp only [x]
    omega
  have h3A := three_mul_A_add_one r
  have h3x : 3 * x + 1 = (3 * a + 1) * 4 ^ r := by
    have : 3 * x + 1 = 3 * a * 4 ^ r + (3 * A r + 1) := by ring
    rw [this, h3A]; ring
  have h2x : 2 * x = 2 * A r + (2 * a) * 4 ^ r := by ring
  have h2A_lt : 2 * A r < 2 ^ (2 * r) := by
    rw [← four_pow_eq_two_pow]; exact two_mul_A_lt_four_pow r
  have hhx : h x = h a * 4 ^ r + 2 * A r := by
    unfold h
    rw [h3x, h2x, four_pow_eq_two_pow]
    have h0 : (3 * a + 1) * 2 ^ (2 * r) = 0 + (3 * a + 1) * 2 ^ (2 * r) := by ring
    rw [h0, xor_add_mul_two_pow (by omega : 0 < 2 ^ (2 * r)) h2A_lt]
    simp [add_comm]
  have h4r_split : 4 ^ r = 4 * 4 ^ (r - 1) := by
    have heq : r = (r - 1) + 1 := by omega
    conv_lhs => rw [heq, Nat.pow_succ]
    ring
  have hSx : S x = (2 * h a) * 4 ^ (r - 1) + A r := by
    rw [S_odd hx_odd, hhx, h4r_split]
    have : h a * (4 * 4 ^ (r - 1)) + 2 * A r = 2 * ((2 * h a) * 4 ^ (r - 1) + A r) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  have hSx_odd : S x % 2 = 1 := by
    rw [hSx]
    have hAr := A_odd hr
    have heven : (2 * h a * 4 ^ (r - 1)) % 2 = 0 := by
      have : 2 * h a * 4 ^ (r - 1) = 2 * (h a * 4 ^ (r - 1)) := by ring
      omega
    omega
  set y := S x
  set b := h a
  have hAr_rec : A r = 4 ^ (r - 1) + A (r - 1) := by
    have heq : r = (r - 1) + 1 := by omega
    conv_lhs => rw [heq, A_succ]
  have h3y : 3 * y + 1 = (2 * (3 * b + 2)) * 4 ^ (r - 1) := by
    have h1 : 3 * y + 1 = 6 * b * 4 ^ (r - 1) + (3 * A r + 1) := by rw [hSx]; ring
    rw [h1, h3A, h4r_split]; ring
  have h2y : 2 * y = 2 * A (r - 1) + (4 * b + 2) * 4 ^ (r - 1) := by
    rw [hSx, hAr_rec]; ring
  have h2Am_lt : 2 * A (r - 1) < 2 ^ (2 * (r - 1)) := by
    rw [← four_pow_eq_two_pow]; exact two_mul_A_lt_four_pow (r - 1)
  have hhy : h y = 2 * (g b * 4 ^ (r - 1) + A (r - 1)) := by
    unfold h
    rw [h3y, h2y, four_pow_eq_two_pow]
    have h0 : 2 * (3 * b + 2) * 2 ^ (2 * (r - 1)) =
        0 + (2 * (3 * b + 2)) * 2 ^ (2 * (r - 1)) := by ring
    rw [h0, xor_add_mul_two_pow (by omega : 0 < 2 ^ (2 * (r - 1))) h2Am_lt]
    have hzero : 0 ^^^ (2 * A (r - 1)) = 2 * A (r - 1) := Nat.zero_xor _
    have htop : (2 * (3 * b + 2)) ^^^ (4 * b + 2) = 2 * g b := by
      have h4b : 4 * b + 2 = 2 * (2 * b + 1) := by ring
      rw [h4b, two_mul_xor_two_mul, ← two_mul_xor_one b]
      unfold g
      rw [Nat.xor_assoc]
    rw [hzero, htop, ← four_pow_eq_two_pow]
    ring
  have hSy : S y = g b * 4 ^ (r - 1) + A (r - 1) := by
    rw [S_odd hSx_odd, hhy, Nat.mul_div_cancel_left _ (by omega)]
  have hT2 : T^[2] x = y := by
    show T (T x) = S x
    exact (S_eq_T_two_of_odd hx_odd).symm
  have hT3 : T^[3] x = 2 * (g b * 4 ^ (r - 1) + A (r - 1)) := by
    rw [show (3 : ℕ) = 2 + 1 by decide, Function.iterate_succ_apply', hT2, T_odd hSx_odd, hhy]
  have hT4 : T^[4] x = g b * 4 ^ (r - 1) + A (r - 1) := by
    rw [show (4 : ℕ) = 3 + 1 by decide, Function.iterate_succ_apply', hT3,
      T_even (by omega), Nat.mul_div_cancel_left _ (by omega)]
  have hS2 : S^[2] x = g b * 4 ^ (r - 1) + A (r - 1) := by
    show S (S x) = g b * 4 ^ (r - 1) + A (r - 1)
    exact hSy
  exact ⟨hx_odd, hSx_odd, hhx, hT2, hT3, hT4, hS2⟩

/-! ## Section 3: Base-16 Nibble Embedding `Phi : Polynomial (ZMod 2) → ℕ` -/

/-- Evaluate a polynomial `P ∈ (ZMod 2)[X]` at `x = 16` by identifying coefficients in `{0, 1}`. -/
def eval16 (P : Polynomial (ZMod 2)) : ℕ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).val * 16 ^ i

/-- The base-16 embedding `Φ(P) = 6 · P(16)`. -/
def Phi (P : Polynomial (ZMod 2)) : ℕ :=
  6 * eval16 P

/-- Shift-right polynomial `(P - P(0)) / X` in `(ZMod 2)[X]`. -/
noncomputable def shiftPoly (P : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range P.natDegree, C (P.coeff (i + 1)) * X ^ i

theorem eval16_eq_sum_range {P : Polynomial (ZMod 2)} {N : ℕ} (hN : P.natDegree + 1 ≤ N) :
    eval16 P = ∑ i ∈ Finset.range N, (P.coeff i).val * 16 ^ i := by
  unfold eval16
  apply Finset.sum_subset (Finset.range_mono hN)
  intro i _ hi
  rw [Finset.mem_range] at hi
  have hgt : P.natDegree < i := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  simp

theorem eval16_zero : eval16 0 = 0 := by
  unfold eval16
  simp

theorem eval16_C (c : ZMod 2) : eval16 (C c) = c.val := by
  unfold eval16
  simp

theorem eval16_one : eval16 1 = 1 := by
  have h : (1 : Polynomial (ZMod 2)) = C 1 := by simp
  rw [h, eval16_C]
  rfl

theorem eval16_C_add_X_mul (c : ZMod 2) (Q : Polynomial (ZMod 2)) :
    eval16 (C c + X * Q) = c.val + 16 * eval16 Q := by
  set P := C c + X * Q
  set M := max P.natDegree (Q.natDegree + 1)
  have hN1 : P.natDegree + 1 ≤ M + 1 := by omega
  have hN2 : Q.natDegree + 1 ≤ M := by omega
  rw [eval16_eq_sum_range hN1, Finset.sum_range_succ']
  have hc0 : P.coeff 0 = c := by simp [P]
  have hc_succ : ∀ i : ℕ, P.coeff (i + 1) = Q.coeff i := by
    intro i
    simp [P, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul]
  simp only [hc0, hc_succ, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  rw [eval16_eq_sum_range hN2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ']
  ring

theorem eval16_X_pow (m : ℕ) : eval16 (X ^ m) = 16 ^ m := by
  induction m with
  | zero => simpa using eval16_one
  | succ m ih =>
    have h : (X : Polynomial (ZMod 2)) ^ (m + 1) = C 0 + X * X ^ m := by
      simp [pow_succ']
    rw [h, eval16_C_add_X_mul, ih]
    simp [pow_succ']

theorem coeff_shiftPoly (P : Polynomial (ZMod 2)) (j : ℕ) :
    (shiftPoly P).coeff j = P.coeff (j + 1) := by
  unfold shiftPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hj
  · rfl
  · rw [Finset.mem_range] at hj
    symm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem C_add_X_mul_shiftPoly (P : Polynomial (ZMod 2)) :
    C (P.coeff 0) + X * shiftPoly P = P := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp [Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, coeff_shiftPoly]

theorem natDegree_shiftPoly_lt {P : Polynomial (ZMod 2)} (hdeg : 1 ≤ P.natDegree) :
    (shiftPoly P).natDegree < P.natDegree := by
  have hle : (shiftPoly P).natDegree ≤ P.natDegree - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_shiftPoly]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  omega

/-- Carry-parameterized combined odd-odd step used in the nibble induction of Step 2:
at `c = 1`, `Gstep 1 a = g (h a)`. -/
def Gstep (c a : ℕ) : ℕ :=
  let b := (3 * a + c) ^^^ (2 * a)
  (3 * b + 2 * c) ^^^ (2 * b + c)

theorem Gstep_one (a : ℕ) : Gstep 1 a = g (h a) := by
  unfold Gstep g h
  dsimp only
  rw [← two_mul_xor_one ((3 * a + 1) ^^^ (2 * a)), Nat.xor_assoc]

/-- Nibble-level induction for Step 2: for every `P ∈ (ZMod 2)[X]` and carry `c ∈ {0, 1}`,
`Gstep c (Phi P) = Phi ((X + 1) * P + C (c : ZMod 2))`. -/
theorem Gstep_Phi : ∀ (d : ℕ) (P : Polynomial (ZMod 2)), P.natDegree ≤ d →
    ∀ c : ℕ, c < 2 → Gstep c (Phi P) = Phi ((X + 1) * P + C (c : ZMod 2)) := by
  intro d
  induction d with
  | zero =>
    intro P hdeg c hc
    have hP : P = C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    rw [hP]
    set p0 := (P.coeff 0).val
    have hp0 : p0 < 2 := (P.coeff 0).val_lt
    have hCeq : P.coeff 0 = (p0 : ZMod 2) := by
      simp [p0]
    rw [hCeq]
    have hPhi0 : Phi (C (p0 : ZMod 2)) = 6 * p0 := by
      unfold Phi; rw [eval16_C]; simp [p0]
    have hpoly : (X + 1) * C (p0 : ZMod 2) + C (c : ZMod 2) =
        C ((p0 : ZMod 2) + (c : ZMod 2)) + X * C (p0 : ZMod 2) := by
      rw [map_add]; ring
    rw [hPhi0, hpoly]
    unfold Phi
    rw [eval16_C_add_X_mul, eval16_C]
    have hval_p0 : ((p0 : ZMod 2)).val = p0 := by simp [p0]
    have hval_add : ((p0 : ZMod 2) + (c : ZMod 2)).val = (p0 + c) % 2 := by
      rw [ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hp0,
        Nat.mod_eq_of_lt hc]
    rw [hval_p0, hval_add]
    interval_cases p0 <;> interval_cases c <;> decide
  | succ d ih =>
    intro P hdeg c hc
    by_cases hdeg0 : P.natDegree = 0
    · exact ih P (by omega) c hc
    · set p0 := (P.coeff 0).val
      have hp0 : p0 < 2 := (P.coeff 0).val_lt
      set Q := shiftPoly P
      have hQdeg : Q.natDegree ≤ d := by
        dsimp only [Q]
        have hlt := natDegree_shiftPoly_lt (by omega : 1 ≤ P.natDegree)
        omega
      have hPsplit : P = C (P.coeff 0) + X * Q := (C_add_X_mul_shiftPoly P).symm
      have hPhiP : Phi P = 6 * p0 + Phi Q * 16 := by
        unfold Phi
        conv_lhs => rw [hPsplit, eval16_C_add_X_mul]
        ring
      -- Nibble decomposition of `b = (3 * Phi P + c) ⊕ (2 * Phi P)` and `Gstep c (Phi P)`.
      set a' := Phi Q
      set b' := (3 * a' + p0) ^^^ (2 * a')
      have h3a : 3 * Phi P + c = (2 * p0 + c) + (3 * a' + p0) * 16 := by rw [hPhiP]; ring
      have h2a : 2 * Phi P = 12 * p0 + (2 * a') * 16 := by rw [hPhiP]; ring
      have hb_eq : (3 * Phi P + c) ^^^ (2 * Phi P) = (14 * p0 + c) + b' * 16 := by
        rw [h3a, h2a]
        have hxor := xor_add_mul_two_pow (m := 4) (u := 2 * p0 + c) (v := 12 * p0)
          (by omega) (by omega) (3 * a' + p0) (2 * a')
        have h16 : 2 ^ 4 = 16 := by decide
        rw [h16] at hxor
        rw [hxor]
        have hlow : (2 * p0 + c) ^^^ (12 * p0) = 14 * p0 + c := by
          interval_cases p0 <;> interval_cases c <;> decide
        rw [hlow]
      set b := (3 * Phi P + c) ^^^ (2 * Phi P)
      have h3b : 3 * b + 2 * c = (10 * p0 + 5 * c) + (3 * b' + 2 * p0) * 16 := by
        rw [hb_eq]; ring
      have h2b : 2 * b + c = (12 * p0 + 3 * c) + (2 * b' + p0) * 16 := by
        rw [hb_eq]; ring
      have hG_split : Gstep c (Phi P) =
          6 * ((p0 + c) % 2) + Gstep p0 a' * 16 := by
        unfold Gstep
        dsimp only
        change (3 * b + 2 * c) ^^^ (2 * b + c) = 6 * ((p0 + c) % 2) +
          ((3 * b' + 2 * p0) ^^^ (2 * b' + p0)) * 16
        rw [h3b, h2b]
        have hxor := xor_add_mul_two_pow (m := 4) (u := 10 * p0 + 5 * c) (v := 12 * p0 + 3 * c)
          (by omega) (by omega) (3 * b' + 2 * p0) (2 * b' + p0)
        have h16 : 2 ^ 4 = 16 := by decide
        rw [h16] at hxor
        rw [hxor]
        have hlow : (10 * p0 + 5 * c) ^^^ (12 * p0 + 3 * c) = 6 * ((p0 + c) % 2) := by
          interval_cases p0 <;> interval_cases c <;> decide
        rw [hlow]
      rw [hG_split, ih Q hQdeg p0 hp0]
      have hCeq : P.coeff 0 = (p0 : ZMod 2) := by simp [p0]
      have hpoly : (X + 1) * P + C (c : ZMod 2) =
          C ((p0 : ZMod 2) + (c : ZMod 2)) + X * ((X + 1) * Q + C (p0 : ZMod 2)) := by
        conv_lhs => rw [hPsplit, hCeq]
        rw [map_add]
        ring
      rw [hpoly]
      unfold Phi
      rw [eval16_C_add_X_mul]
      have hval_add : ((p0 : ZMod 2) + (c : ZMod 2)).val = (p0 + c) % 2 := by
        rw [ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hp0,
          Nat.mod_eq_of_lt hc]
      rw [hval_add]
      ring

/-- **Step 2 (Base-16 nibble reduction, eq. (6) in Draft 1):**
`g (h (Phi P)) = Phi ((X + 1) * P + 1)` for every `P : Polynomial (ZMod 2)`. -/
theorem g_h_Phi (P : Polynomial (ZMod 2)) :
    g (h (Phi P)) = Phi ((X + 1) * P + 1) := by
  rw [← Gstep_one, Gstep_Phi P.natDegree P le_rfl 1 (by omega)]
  simp

/-! ## Section 4: Polynomial Orbit `D k` and Part 1 of Theorem 4 -/

/-- Recursive polynomials `D_k ∈ (ZMod 2)[X]` defined by `D_0 = 0`, `D_{k+1} = (X + 1) D_k + 1`,
satisfying `X · D_k = (X + 1)^k + 1`. -/
noncomputable def D (k : ℕ) : Polynomial (ZMod 2) :=
  Nat.rec 0 (fun _ acc => (X + 1) * acc + 1) k

theorem D_zero : D 0 = 0 := rfl

theorem two_mul_poly_eq_zero (P : Polynomial (ZMod 2)) : P + P = 0 := by
  ext n
  simp only [Polynomial.coeff_add, Polynomial.coeff_zero]
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc P.coeff n + P.coeff n = (2 : ZMod 2) * P.coeff n := by ring
    _ = 0 := by rw [h2, zero_mul]

/-- Closed-form polynomial identity: `X * D k = (X + 1)^k + 1` in `(ZMod 2)[X]`. -/
theorem X_mul_D (k : ℕ) : X * D k = (X + 1) ^ k + 1 := by
  induction k with
  | zero =>
    simp [D_zero, two_mul_poly_eq_zero]
  | succ k ih =>
    calc X * D (k + 1)
        = X * ((X + 1) * D k + 1) := rfl
      _ = (X + 1) * (X * D k) + X := by ring
      _ = (X + 1) * ((X + 1) ^ k + 1) + X := by rw [ih]
      _ = (X + 1) ^ (k + 1) + 1 + (X + X) := by ring
      _ = (X + 1) ^ (k + 1) + 1 := by rw [two_mul_poly_eq_zero, add_zero]

/-- Step-by-step invariant along the alternating orbit `A k`: for every `m ≤ k`,
`T^[4 * m] (A k) = S^[2 * m] (A k) = Phi (D m) * 4^(k - m) + A (k - m)`. -/
theorem alternating_invariant (k : ℕ) : ∀ m ≤ k,
    T^[4 * m] (A k) = Phi (D m) * 4 ^ (k - m) + A (k - m) ∧
    S^[2 * m] (A k) = Phi (D m) * 4 ^ (k - m) + A (k - m) := by
  intro m hm
  induction m with
  | zero =>
    simp [D_zero, Phi, eval16_zero]
  | succ m ih =>
    rcases ih (by omega) with ⟨hTm, hSm⟩
    have hrem : 1 ≤ k - m := by omega
    have hstrip := tail_strip (Phi (D m)) hrem
    have hTstep : T^[4 * (m + 1)] (A k) = T^[4] (T^[4 * m] (A k)) := by
      rw [show 4 * (m + 1) = 4 + 4 * m by omega, Function.iterate_add_apply]
    have hSstep : S^[2 * (m + 1)] (A k) = S^[2] (S^[2 * m] (A k)) := by
      rw [show 2 * (m + 1) = 2 + 2 * m by omega, Function.iterate_add_apply]
    have hsub : k - m - 1 = k - (m + 1) := by omega
    rw [hTstep, hTm, hstrip.2.2.2.2.2.1, g_h_Phi, hsub]
    rw [hSstep, hSm, hstrip.2.2.2.2.2.2, g_h_Phi, hsub]
    exact ⟨rfl, rfl⟩

/-- **Theorem 4, Part 1:** After `4k` plain steps (`2k` shortcut steps),
`T^[4k] (A k) = S^[2k] (A k) = Phi (D k) = 6 * eval16 (D k)` for every `k ≥ 1`. -/
theorem alternating_at_4k (k : ℕ) :
    T^[4 * k] (A k) = Phi (D k) ∧
    S^[2 * k] (A k) = Phi (D k) ∧
    Phi (D k) = 6 * eval16 (D k) := by
  have h := alternating_invariant k k le_rfl
  simp only [Nat.sub_self, pow_zero, mul_one, A_zero, add_zero] at h
  exact ⟨h.1, h.2, rfl⟩

/-- Preceding plain iterate at step `4k - 1` (for `k ≥ 1`): `T^[4k - 1] (A k) = 2 * Phi (D k)`. -/
theorem alternating_at_4k_sub_one {k : ℕ} (hk : 1 ≤ k) :
    T^[4 * k - 1] (A k) = 2 * Phi (D k) := by
  have hprev := (alternating_invariant k (k - 1) (by omega)).1
  have hsub : k - (k - 1) = 1 := by omega
  rw [hsub] at hprev
  have hstrip := tail_strip (Phi (D (k - 1))) (r := 1) le_rfl
  have hsplit : 4 * k - 1 = 3 + 4 * (k - 1) := by omega
  rw [hsplit, Function.iterate_add_apply, hprev, hstrip.2.2.2.2.1, g_h_Phi]
  have hDk : (X + 1) * D (k - 1) + 1 = D k := by
    have heq : k = (k - 1) + 1 := by omega
    conv_rhs => rw [heq]
    rfl
  rw [hDk]
  simp [A_zero]

/-! ## Section 5: Power-of-Two Specialization `k = 2^j` (`j ≥ 1`) and `j = 0` Exception -/

/-- Frobenius identity in `(ZMod 2)[X]`: `(X + 1)^(2^j) = X^(2^j) + 1`. -/
theorem X_add_one_pow_two_pow (j : ℕ) :
    ((X : Polynomial (ZMod 2)) + 1) ^ (2 ^ j) = X ^ (2 ^ j) + 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsq : ∀ P Q : Polynomial (ZMod 2), (P + Q) ^ 2 = P ^ 2 + Q ^ 2 := by
      intro P Q
      calc (P + Q) ^ 2 = P ^ 2 + Q ^ 2 + (P * Q + P * Q) := by ring
        _ = P ^ 2 + Q ^ 2 := by rw [two_mul_poly_eq_zero, add_zero]
    rw [pow_succ, pow_mul, ih, hsq, ← pow_mul, one_pow]

/-- For every `j ≥ 1`, `D (2^j) = X^(2^j - 1)` in `(ZMod 2)[X]`. -/
theorem D_two_pow {j : ℕ} (_hj : 1 ≤ j) : D (2 ^ j) = X ^ (2 ^ j - 1) := by
  have hXne : (X : Polynomial (ZMod 2)) ≠ 0 := Polynomial.X_ne_zero
  apply mul_left_cancel₀ hXne
  rw [X_mul_D, X_add_one_pow_two_pow, add_assoc, two_mul_poly_eq_zero, add_zero]
  have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  conv_rhs => rw [← pow_succ']
  have : 2 ^ j - 1 + 1 = 2 ^ j := by omega
  rw [this]

/-- At `k = 2^j` (`j ≥ 1`), `Phi (D k) = 3 * 2^(4k - 3)`. -/
theorem Phi_D_two_pow {j : ℕ} (hj : 1 ≤ j) :
    Phi (D (2 ^ j)) = 3 * 2 ^ (4 * 2 ^ j - 3) := by
  rw [D_two_pow hj]
  unfold Phi
  rw [eval16_X_pow]
  have hk : 2 ≤ 2 ^ j := by
    have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
    simpa using this
  have h16 : (16 : ℕ) = 2 ^ 4 := by decide
  rw [h16, ← pow_mul]
  have hmul : 6 * 2 ^ (4 * (2 ^ j - 1)) = 3 * (2 * 2 ^ (4 * (2 ^ j - 1))) := by ring
  rw [hmul, ← pow_succ']
  congr 2
  omega

/-- Exact peak value at step `4k - 1` and exact convergence to `3` at step `8k - 3`
for `k = 2^j` (`j ≥ 1`). -/
theorem alternating_two_pow_peak_and_three {j : ℕ} (hj : 1 ≤ j) :
    let k := 2 ^ j
    T^[4 * k - 1] (A k) = 3 * 2 ^ (4 * k - 2) ∧
    T^[4 * k] (A k) = 3 * 2 ^ (4 * k - 3) ∧
    T^[8 * k - 3] (A k) = 3 := by
  dsimp only
  set k := 2 ^ j
  have hk : 2 ≤ k := by
    have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
    simpa [k] using this
  have h4k : T^[4 * k] (A k) = 3 * 2 ^ (4 * k - 3) := by
    rw [(alternating_at_4k k).1, Phi_D_two_pow hj]
  have h4km1 : T^[4 * k - 1] (A k) = 3 * 2 ^ (4 * k - 2) := by
    rw [alternating_at_4k_sub_one (by omega), Phi_D_two_pow hj]
    have hpow : 2 ^ (4 * k - 2) = 2 * 2 ^ (4 * k - 3) := by
      have heq : 4 * k - 2 = (4 * k - 3) + 1 := by omega
      conv_lhs => rw [heq, Nat.pow_succ]
      ring
    rw [hpow]; ring
  have h8km3 : T^[8 * k - 3] (A k) = 3 := by
    have hsplit : 8 * k - 3 = (4 * k - 2) + (4 * k - 1) := by omega
    rw [hsplit, Function.iterate_add_apply, h4km1,
      T_iterate_three_mul_pow_two (4 * k - 2) (4 * k - 2) le_rfl]
    simp
  exact ⟨h4km1, h4k, h8km3⟩

/-- First step from `A k` enters the `11`-regime immediately with `bitLen (T (A k)) = 2 * k + 1`
for every `k ≥ 1`. -/
theorem alternating_step1_in11 {k : ℕ} (hk : 1 ≤ k) :
    in11Regime (T (A k)) ∧ bitLen (T (A k)) = 2 * k + 1 := by
  have hstrip := tail_strip 0 hk
  simp only [zero_mul, zero_add] at hstrip
  have hTA : T (A k) = 4 ^ k + 2 * A k := by
    rw [T_odd hstrip.1, hstrip.2.2.1]
    have hh0 : h 0 = 1 := by decide
    rw [hh0, one_mul]
  rw [hTA]
  have h3A := three_mul_A_add_one k
  have h4_ge : 4 ≤ 4 ^ k := by
    have : 4 ^ 1 ≤ 4 ^ k := Nat.pow_le_pow_right (by omega) hk
    simpa using this
  have hpow1 : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [four_pow_eq_two_pow, Nat.pow_succ]; ring
  have hpow0 : 2 ^ (2 * k) = 4 ^ k := (four_pow_eq_two_pow k).symm
  have hpowm1 : 2 * 2 ^ (2 * k - 1) = 4 ^ k := by
    rw [four_pow_eq_two_pow]
    have heq : 2 * k = (2 * k - 1) + 1 := by omega
    conv_rhs => rw [heq, Nat.pow_succ]
    ring
  have hbl : bitLen (4 ^ k + 2 * A k) = 2 * k + 1 := by
    rw [bitLen_eq_iff (by omega)]
    refine ⟨by omega, ?_, ?_⟩
    · simp only [Nat.add_sub_cancel]; omega
    · omega
  refine ⟨⟨by omega, ?_, ?_⟩, hbl⟩
  · rw [hbl]
    have hsub : 2 * k + 1 - 2 = 2 * k - 1 := by omega
    rw [hsub]
    omega
  · rw [hbl]; omega

/-- Exact parity alternation and bit-length climb on `[1, 4k - 1]` for every `k ≥ 1`:
for `0 ≤ s < 2k`, `T^[2s] (A k)` is odd, `T^[2s + 1] (A k)` is even, and
`bitLen (T^[2s + 1] (A k)) = 2k + 1 + s` and `bitLen (T^[2s + 2] (A k)) = 2k + s`. -/
theorem alternating_bitLen_climb {k : ℕ} (hk : 1 ≤ k) :
    ∀ s < 2 * k,
      (T^[2 * s] (A k)) % 2 = 1 ∧
      (T^[2 * s + 1] (A k)) % 2 = 0 ∧
      bitLen (T^[2 * s + 1] (A k)) = 2 * k + 1 + s ∧
      bitLen (T^[2 * s + 2] (A k)) = 2 * k + s := by
  -- First establish parity at every `2 * s` (`s < 2 * k`).
  have hpar : ∀ s < 2 * k, (T^[2 * s] (A k)) % 2 = 1 := by
    intro s hs
    set m := s / 2
    have hm : m < k := by omega
    have hinv := (alternating_invariant k m (by omega)).1
    have hstrip := tail_strip (Phi (D m)) (r := k - m) (by omega)
    by_cases hse : s % 2 = 0
    · have heq : 2 * s = 4 * m := by omega
      rw [heq, hinv]
      exact hstrip.1
    · have heq : 2 * s = 2 + 4 * m := by omega
      rw [heq, Function.iterate_add_apply, hinv, hstrip.2.2.2.1]
      exact hstrip.2.1
  have hstep1 := alternating_step1_in11 hk
  intro s hs
  induction s with
  | zero =>
    have ho0 : (A k) % 2 = 1 := by simpa using hpar 0 (by omega)
    have he1 : (T (A k)) % 2 = 0 := by rw [T_odd ho0]; exact h_even_of_odd ho0
    have hbl2 : bitLen (T^[2] (A k)) = 2 * k := by
      show bitLen (T (T (A k))) = 2 * k
      rw [bitLen_T_even_of_in11 hstep1.1 he1, hstep1.2]
      omega
    exact ⟨ho0, he1, by simpa using hstep1.2, hbl2⟩
  | succ s ih =>
    rcases ih (by omega) with ⟨_, _, _, hbl_prev⟩
    have ho : (T^[2 * (s + 1)] (A k)) % 2 = 1 := hpar (s + 1) hs
    have hin : in11Regime (T^[2 * (s + 1)] (A k)) := by
      have hsplit : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
      rw [hsplit, Function.iterate_add_apply]
      exact in11Regime_T_iterate hstep1.1 (2 * s + 1)
    have he : (T^[2 * (s + 1) + 1] (A k)) % 2 = 0 := by
      rw [Function.iterate_succ_apply', T_odd ho]
      exact h_even_of_odd ho
    have hbl1 : bitLen (T^[2 * (s + 1) + 1] (A k)) = 2 * k + 1 + (s + 1) := by
      rw [Function.iterate_succ_apply', bitLen_T_odd_of_in11 hin ho]
      have : 2 * (s + 1) = 2 * s + 2 := by omega
      rw [this, hbl_prev]
      omega
    have hin1 : in11Regime (T^[2 * (s + 1) + 1] (A k)) := by
      rw [Function.iterate_succ_apply']
      exact in11Regime_T hin
    have hbl2 : bitLen (T^[2 * (s + 1) + 2] (A k)) = 2 * k + (s + 1) := by
      have hsplit : 2 * (s + 1) + 2 = (2 * (s + 1) + 1) + 1 := by omega
      rw [hsplit, Function.iterate_succ_apply', bitLen_T_even_of_in11 hin1 he, hbl1]
      omega
    exact ⟨ho, he, hbl1, hbl2⟩

/-- **Strict global peak and exact first hitting time of `3`** for `k = 2^j` (`j ≥ 1`). -/
theorem alternating_two_pow_strict_peak_and_first_hit {j : ℕ} (hj : 1 ≤ j) :
    let k := 2 ^ j
    (∀ t : ℕ, t ≠ 4 * k - 1 → T^[t] (A k) < 3 * 2 ^ (4 * k - 2)) ∧
    (∀ t : ℕ, t < 8 * k - 3 → T^[t] (A k) ≠ 3) := by
  dsimp only
  set k := 2 ^ j
  have hk : 2 ≤ k := by
    have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
    simpa [k] using this
  have hmain := alternating_two_pow_peak_and_three hj
  have hpeak_val : T^[4 * k - 1] (A k) = 3 * 2 ^ (4 * k - 2) := hmain.1
  have hpeak_bl : bitLen (3 * 2 ^ (4 * k - 2)) = 4 * k := by
    have hbl := (alternating_bitLen_climb (k := k) (by omega) (2 * k - 1) (by omega)).2.2.1
    have hidx : 2 * (2 * k - 1) + 1 = 4 * k - 1 := by omega
    rw [hidx, hpeak_val] at hbl
    omega
  constructor
  · intro t htne
    by_cases ht0 : t = 0
    · subst ht0
      apply lt_of_bitLen_lt
      simp only [Function.iterate_zero, id_eq]
      rw [bitLen_A (k := k) (by omega), hpeak_bl]
      omega
    · by_cases ht_climb : t < 4 * k - 1
      · apply lt_of_bitLen_lt
        rw [hpeak_bl]
        by_cases hodd : t % 2 = 1
        · set s := (t - 1) / 2
          have hbl := (alternating_bitLen_climb (k := k) (by omega) s (by omega)).2.2.1
          have hidx : 2 * s + 1 = t := by omega
          rw [hidx] at hbl
          omega
        · set s := t / 2 - 1
          have hbl := (alternating_bitLen_climb (k := k) (by omega) s (by omega)).2.2.2
          have hidx : 2 * s + 2 = t := by omega
          rw [hidx] at hbl
          omega
      · by_cases ht_desc : t ≤ 8 * k - 3
        · have hgt : 4 * k - 1 < t := by omega
          have hsplit : t = (t - (4 * k - 1)) + (4 * k - 1) := by omega
          rw [hsplit, Function.iterate_add_apply, hpeak_val,
            T_iterate_three_mul_pow_two (4 * k - 2) (t - (4 * k - 1)) (by omega)]
          have hexp : 4 * k - 2 - (t - (4 * k - 1)) < 4 * k - 2 := by omega
          have hpow := Nat.pow_lt_pow_right (by omega : 1 < 2) hexp
          omega
        · have hsplit : t = (t - (8 * k - 3)) + (8 * k - 3) := by omega
          rw [hsplit, Function.iterate_add_apply, hmain.2.2]
          have hloop := T_iterate_inTrivialLoop (Or.inl rfl) (t - (8 * k - 3))
          have hpow : 2 ^ 6 ≤ 2 ^ (4 * k - 2) := Nat.pow_le_pow_right (by omega) (by omega)
          rcases hloop with h3 | h12 | h6 <;> omega
  · intro t htlt
    by_cases ht0 : t = 0
    · subst ht0
      simp only [Function.iterate_zero, id_eq]
      have hbl := bitLen_A (k := k) (by omega)
      intro h3; rw [h3, bitLen_three] at hbl; omega
    · by_cases ht_climb : t ≤ 4 * k - 1
      · intro h3
        have hbl3 : bitLen (T^[t] (A k)) = 2 := by rw [h3, bitLen_three]
        by_cases hodd : t % 2 = 1
        · set s := (t - 1) / 2
          have hbl := (alternating_bitLen_climb (k := k) (by omega) s (by omega)).2.2.1
          have hidx : 2 * s + 1 = t := by omega
          rw [hidx] at hbl
          omega
        · set s := t / 2 - 1
          have hbl := (alternating_bitLen_climb (k := k) (by omega) s (by omega)).2.2.2
          have hidx : 2 * s + 2 = t := by omega
          rw [hidx] at hbl
          omega
      · have hsplit : t = (t - (4 * k - 1)) + (4 * k - 1) := by omega
        rw [hsplit, Function.iterate_add_apply, hpeak_val,
          T_iterate_three_mul_pow_two (4 * k - 2) (t - (4 * k - 1)) (by omega)]
        have hpow : 2 ^ 1 ≤ 2 ^ (4 * k - 2 - (t - (4 * k - 1))) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega

/-- Algebraic identity for every `k ≥ 1`:
`(3 * 2^(4k - 2)) / A_k^2 = (27 / 4) / (1 - (1/2)^(2k))^2`. This theorem does not assert that
`3 * 2^(4k - 2)` is the maximum of the orbit of `A k`. The strict-global-maximum statement is
proved here for `k = 2^j` with `j ≥ 1` (`alternating_two_pow_strict_peak_and_first_hit`); for
`k = 1` the value `12` is also the orbit maximum, though not strictly (direct computation
`1 → 6 → 3 → 12 → 6 → …`, not stated as a theorem); no claim is made for other `k`. -/
theorem alternating_peak_ratio_eq {k : ℕ} (hk : 1 ≤ k) :
    (3 * (2 : ℝ) ^ (4 * k - 2)) / ((A k : ℝ) ^ 2) =
      (27 / 4 : ℝ) / (1 - (1 / 2 : ℝ) ^ (2 * k)) ^ 2 := by
  have h3A : (3 : ℝ) * (A k : ℝ) + 1 = (2 : ℝ) ^ (2 * k) := by
    have hnat : 3 * A k + 1 = 2 ^ (2 * k) := by
      rw [← four_pow_eq_two_pow]; exact three_mul_A_add_one k
    exact_mod_cast hnat
  have h2pos : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  have hA_eq : (A k : ℝ) = ((2 : ℝ) ^ (2 * k) - 1) / 3 := by linarith
  have h1sub : 1 - (1 / 2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ (2 * k) - 1) / (2 : ℝ) ^ (2 * k) := by
    rw [one_div, inv_pow]
    field_simp [h2pos]
  have hnum : (2 : ℝ) ^ (4 * k - 2) = ((2 : ℝ) ^ (2 * k)) ^ 2 / 4 := by
    have hexp : 4 * k = (4 * k - 2) + 2 := by omega
    have h4 : (2 : ℝ) ^ (4 * k) = (2 : ℝ) ^ (4 * k - 2) * 4 := by
      conv_lhs => rw [hexp, pow_add]
      norm_num
    have hsq : (2 : ℝ) ^ (4 * k) = ((2 : ℝ) ^ (2 * k)) ^ 2 := by
      rw [← pow_mul]; congr 1; omega
    linarith
  have hAne : (2 : ℝ) ^ (2 * k) - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (2 * k) := by
      have hnat : 1 < 2 ^ (2 * k) := by
        have : 2 ^ 1 ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      exact_mod_cast hnat
    linarith
  rw [hA_eq, h1sub, hnum]
  field_simp [h2pos, hAne]
  ring

/-- Asymptotic peak-to-square limit: as `j → ∞`, `peak(A_{2^j}) / A_{2^j}^2 → 27/4 = 6.75`. -/
theorem alternating_peak_ratio_tendsto :
    Filter.Tendsto
      (fun j : ℕ => (3 * (2 : ℝ) ^ (4 * 2 ^ j - 2)) / ((A (2 ^ j) : ℝ) ^ 2))
      Filter.atTop (nhds (27 / 4 : ℝ)) := by
  have hfun : (fun j : ℕ => (3 * (2 : ℝ) ^ (4 * 2 ^ j - 2)) / ((A (2 ^ j) : ℝ) ^ 2)) =
      (fun j : ℕ => (27 / 4 : ℝ) / (1 - (1 / 2 : ℝ) ^ (2 * 2 ^ j)) ^ 2) := by
    funext j
    exact alternating_peak_ratio_eq Nat.one_le_two_pow
  rw [hfun]
  have hpow0 : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsub : Filter.Tendsto (fun j : ℕ => 2 * 2 ^ j) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun j hj => ?_⟩
    have h1 : j < 2 ^ j := Nat.lt_two_pow_self
    omega
  have hhalf : Filter.Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ (2 * 2 ^ j)) Filter.atTop (nhds 0) :=
    hpow0.comp hsub
  have hden : Filter.Tendsto (fun j : ℕ => (1 - (1 / 2 : ℝ) ^ (2 * 2 ^ j)) ^ 2)
      Filter.atTop (nhds ((1 - 0) ^ 2)) :=
    (tendsto_const_nhds.sub hhalf).pow 2
  have hquot : Filter.Tendsto (fun j : ℕ => (27 / 4 : ℝ) / (1 - (1 / 2 : ℝ) ^ (2 * 2 ^ j)) ^ 2)
      Filter.atTop (nhds ((27 / 4 : ℝ) / (1 - 0) ^ 2)) :=
    tendsto_const_nhds.div hden (by norm_num : (1 - (0 : ℝ)) ^ 2 ≠ 0)
  simpa using hquot

/-- Case `j = 0` (`k = 1`): `A 1 = 1 → 6 → 3` reaches `3` in `2` steps (not `8 * 1 - 3 = 5`),
with maximum `6` through this first hit of `3` (not `3 * 2^(4 * 1 - 2) = 12`). The global orbit
maximum is `12 = 3 * 2^(4 * 1 - 2)`, reached afterwards on the cycle `3 → 12 → 6 → 3` and
recurring, so it is not strict (direct computation, not part of this theorem's statement). -/
theorem alternating_j0_exception :
    A 1 = 1 ∧ T 1 = 6 ∧ T^[2] 1 = 3 ∧
    (∀ t ≤ 2, T^[t] 1 ≤ 6) ∧ (2 ≠ 8 * 1 - 3) ∧ (6 ≠ 3 * 2 ^ (4 * 1 - 2)) := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide⟩
  intro t ht
  interval_cases t <;> decide

/-- **Theorem 4 (`thm:alternating`, bundled):** Exact base-16 `𝔽₂[x]` embedding for all `k ≥ 1`,
and for `k = 2^j` (`j ≥ 1`), strict global peak `3 * 2^(4k - 2)` at step `4k - 1`, exact first
hitting time `8k - 3` to `3`, exact rational peak-to-square ratio tending to `27/4`, plus the
`j = 0` exception `1 → 6 → 3`. -/
theorem theorem4_alternating :
    (∀ k : ℕ, T^[4 * k] (A k) = Phi (D k) ∧ S^[2 * k] (A k) = Phi (D k) ∧
      Phi (D k) = 6 * eval16 (D k)) ∧
    (∀ P : Polynomial (ZMod 2), g (h (Phi P)) = Phi ((X + 1) * P + 1)) ∧
    (∀ j : ℕ, 1 ≤ j →
      let k := 2 ^ j
      T^[4 * k - 1] (A k) = 3 * 2 ^ (4 * k - 2) ∧
      T^[8 * k - 3] (A k) = 3 ∧
      (∀ t : ℕ, t ≠ 4 * k - 1 → T^[t] (A k) < 3 * 2 ^ (4 * k - 2)) ∧
      (∀ t : ℕ, t < 8 * k - 3 → T^[t] (A k) ≠ 3)) ∧
    Filter.Tendsto
      (fun j : ℕ => (3 * (2 : ℝ) ^ (4 * 2 ^ j - 2)) / ((A (2 ^ j) : ℝ) ^ 2))
      Filter.atTop (nhds (27 / 4 : ℝ)) ∧
    (A 1 = 1 ∧ T 1 = 6 ∧ T^[2] 1 = 3) := by
  refine ⟨alternating_at_4k, g_h_Phi, fun j hj => ?_, alternating_peak_ratio_tendsto,
    ⟨alternating_j0_exception.1, alternating_j0_exception.2.1, alternating_j0_exception.2.2.1⟩⟩
  have h1 := alternating_two_pow_peak_and_three hj
  have h2 := alternating_two_pow_strict_peak_and_first_hit hj
  exact ⟨h1.1, h1.2.2, h2.1, h2.2⟩

end XorCollatz
