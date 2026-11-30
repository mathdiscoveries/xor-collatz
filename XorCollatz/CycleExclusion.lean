/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XorCollatz.Defs
public import XorCollatz.Walk11Regime
public import XorCollatz.Alternating

import Mathlib.Tactic

/-!
# Exact `2`-Adic Column Automaton and Short-Cycle Exclusion (`L ≤ 12`)

Formalizes the exact `2`-adic finite-state column automaton (Section 4.2, eq. (7) of Draft 1)
and proves in pure-kernel Lean 4 that NO cycle of `T` other than `3 → 12 → 6 → 3` exists with
shortcut length `1 ≤ L ≤ 12` (equivalently plain period `1 ≤ p ≤ 18`), regardless of element
magnitude:

1. **Golden bit identity:** `add3Carry a k` tracks the carry into column `k` of `a + 2a + 1`,
   giving `(h a).testBit k = xor (a.testBit k) (add3Carry a k)` and
   `a.testBit (k + 1) = xor ((S a).testBit k) (a.testBit 0 && add3Carry a (k + 1))`.
2. **Column automaton soundness:** Every positive shortcut cycle `IsShortcutCycle x L` tracks
   `(stepCol L (cyclePat x L))^[k] (cyclePat x L, cyclePat x L)` column by column and MUST
   reach `(0, 0)`. Consequently:
   - Any parity pattern whose automaton enters a nonzero periodic loop admits NO integer cycle.
   - Any parity pattern reaching `(0, 0)` at column `K` uniquely determines `x` from its first
     `K` columns.
3. **Pure-kernel exclusion through `L ≤ 12`:** Combining Theorem 2 (`shortcutCycle_balanced`,
   restricting to even balanced patterns) with rotation invariance and verified automaton
   witnesses across all `123` balanced necklaces (`L ∈ {2, 4, 6, 8, 10, 12}`):
   - `no_nontrivial_shortcut_cycle_le_12`: every `IsShortcutCycle x L` with `L ≤ 12` satisfies
     `x = 3 ∨ x = 6`.
   - `no_nontrivial_cycle_le_18`: every `IsCycle x p` with `p ≤ 18` satisfies `InTrivialLoop x`.
-/

@[expose] public section

namespace XorCollatz

/-! ## Section 1: Exact Carry-Bit Identity for `3a + 1` and `h(a)` -/

/-- Majority of three booleans (the binary full-adder carry out). -/
def maj (x y z : Bool) : Bool :=
  (x && y) || (x && z) || (y && z)

/-- Carry entering bit position `k` of the schoolbook addition `a + 2a + 1 = 3a + 1`
(with `add3Carry a 0 = true` representing the `+1` carry into bit `0`). -/
def add3Carry (a : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => maj (a.testBit k) ((2 * a).testBit k) (add3Carry a k)

theorem mod_two_pow_succ (n k : ℕ) :
    n % 2 ^ (k + 1) = n % 2 ^ k + (if n.testBit k then 1 else 0) * 2 ^ k := by
  have h1 : n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := (Nat.div_add_mod n (2 ^ k)).symm
  have h2 : n / 2 ^ k = 2 * ((n / 2 ^ k) / 2) + (n / 2 ^ k) % 2 :=
    (Nat.div_add_mod (n / 2 ^ k) 2).symm
  have hbit : (n / 2 ^ k) % 2 = if n.testBit k then 1 else 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hlt : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h : (n / 2 ^ k) % 2 = 1
    · simp [h]
    · simp [h]; omega
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
  have hlt : n % 2 ^ k + ((n / 2 ^ k) % 2) * 2 ^ k < 2 ^ (k + 1) := by
    have hm1 : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hmul : ((n / 2 ^ k) % 2) * 2 ^ k ≤ 2 ^ k := by
      rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h0 | h1
      · rw [h0]; omega
      · rw [h1]; omega
    omega
  have hsplit : n = 2 ^ (k + 1) * ((n / 2 ^ k) / 2) +
      (n % 2 ^ k + ((n / 2 ^ k) % 2) * 2 ^ k) := by
    calc n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := h1
      _ = 2 ^ k * (2 * ((n / 2 ^ k) / 2) + (n / 2 ^ k) % 2) + n % 2 ^ k := by rw [← h2]
      _ = (2 ^ k * 2) * ((n / 2 ^ k) / 2) + (n % 2 ^ k + ((n / 2 ^ k) % 2) * 2 ^ k) := by ring
      _ = 2 ^ (k + 1) * ((n / 2 ^ k) / 2) + (n % 2 ^ k + ((n / 2 ^ k) % 2) * 2 ^ k) := by
        rw [← hpow]
  rw [← hbit]
  conv_lhs => rw [hsplit]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

theorem full_adder_arith (x y z : Bool) :
    (if x then 1 else 0) + (if y then 1 else 0) + (if z then 1 else 0) =
      (if xor (xor x y) z then 1 else 0) + 2 * (if maj x y z then 1 else 0) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- Schoolbook addition invariant for `a + 2a + 1 = 3a + 1` modulo `2^k`. -/
theorem add3_mod_invariant (a : ℕ) : ∀ k : ℕ,
    a % 2 ^ k + (2 * a) % 2 ^ k + 1 =
      (3 * a + 1) % 2 ^ k + (if add3Carry a k then 1 else 0) * 2 ^ k := by
  intro k
  induction k with
  | zero => simp [add3Carry, Nat.mod_one]
  | succ k ih =>
    rw [mod_two_pow_succ a k, mod_two_pow_succ (2 * a) k]
    have hfa := full_adder_arith (a.testBit k) ((2 * a).testBit k) (add3Carry a k)
    set bA := if a.testBit k then 1 else 0
    set bB := if (2 * a).testBit k then 1 else 0
    set bC := if add3Carry a k then 1 else 0
    set bX := if xor (xor (a.testBit k) ((2 * a).testBit k)) (add3Carry a k) then 1 else 0
    set bM := if maj (a.testBit k) ((2 * a).testBit k) (add3Carry a k) then 1 else 0
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
    have hsum : a % 2 ^ k + bA * 2 ^ k + ((2 * a) % 2 ^ k + bB * 2 ^ k) + 1 =
        ((3 * a + 1) % 2 ^ k + bX * 2 ^ k) + bM * 2 ^ (k + 1) := by
      have h1 : a % 2 ^ k + bA * 2 ^ k + ((2 * a) % 2 ^ k + bB * 2 ^ k) + 1 =
          (a % 2 ^ k + (2 * a) % 2 ^ k + 1) + (bA + bB) * 2 ^ k := by ring
      rw [h1, ih]
      have h2 : (3 * a + 1) % 2 ^ k + bC * 2 ^ k + (bA + bB) * 2 ^ k =
          (3 * a + 1) % 2 ^ k + (bA + bB + bC) * 2 ^ k := by ring
      rw [h2, hfa, hpow]
      ring
    have hlt : (3 * a + 1) % 2 ^ k + bX * 2 ^ k < 2 ^ (k + 1) := by
      have hm : (3 * a + 1) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hbx : bX * 2 ^ k ≤ 2 ^ k := by dsimp [bX]; split_ifs <;> omega
      omega
    have hmod_eq : (3 * a + 1) % 2 ^ (k + 1) = (3 * a + 1) % 2 ^ k + bX * 2 ^ k := by
      have hcong : (3 * a + 1) % 2 ^ (k + 1) =
          (a % 2 ^ (k + 1) + (2 * a) % 2 ^ (k + 1) + 1) % 2 ^ (k + 1) := by
        have h3a : 3 * a + 1 = a + 2 * a + 1 := by ring
        rw [h3a, Nat.add_mod, Nat.add_mod a (2 * a)]
        conv_rhs => rw [Nat.add_mod, Nat.add_mod (a % 2 ^ (k + 1)) ((2 * a) % 2 ^ (k + 1)),
          Nat.mod_mod, Nat.mod_mod]
      rw [hcong, mod_two_pow_succ a k, mod_two_pow_succ (2 * a) k, hsum,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    rw [hsum, ← hmod_eq]
    rfl

theorem testBit_three_mul_add_one (a k : ℕ) :
    (3 * a + 1).testBit k = xor (xor (a.testBit k) ((2 * a).testBit k)) (add3Carry a k) := by
  have h1 := add3_mod_invariant a k
  have h2 := add3_mod_invariant a (k + 1)
  rw [mod_two_pow_succ a k, mod_two_pow_succ (2 * a) k, mod_two_pow_succ (3 * a + 1) k] at h2
  have hfa := full_adder_arith (a.testBit k) ((2 * a).testBit k) (add3Carry a k)
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  change _ = _ at h2
  unfold add3Carry at h2
  set bS := if (3 * a + 1).testBit k then 1 else 0
  set bX := if xor (xor (a.testBit k) ((2 * a).testBit k)) (add3Carry a k) then 1 else 0
  have heq_mul : bS * 2 ^ k = bX * 2 ^ k := by
    have hsub : a % 2 ^ k + (if a.testBit k then 1 else 0) * 2 ^ k +
        ((2 * a) % 2 ^ k + (if (2 * a).testBit k then 1 else 0) * 2 ^ k) + 1 =
        (3 * a + 1) % 2 ^ k +
        ((if a.testBit k then 1 else 0) + (if (2 * a).testBit k then 1 else 0) +
          (if add3Carry a k then 1 else 0)) * 2 ^ k := by
      have : a % 2 ^ k + (if a.testBit k then 1 else 0) * 2 ^ k +
          ((2 * a) % 2 ^ k + (if (2 * a).testBit k then 1 else 0) * 2 ^ k) + 1 =
          (a % 2 ^ k + (2 * a) % 2 ^ k + 1) +
          ((if a.testBit k then 1 else 0) + (if (2 * a).testBit k then 1 else 0)) * 2 ^ k := by
        ring
      rw [this, h1]; ring
    rw [hsub, hfa, hpow] at h2
    linarith
  have heq_bit : bS = bX := Nat.eq_of_mul_eq_mul_right hpos heq_mul
  dsimp [bS, bX] at heq_bit
  cases hL : (3 * a + 1).testBit k <;>
    cases hR : xor (xor (a.testBit k) ((2 * a).testBit k)) (add3Carry a k) <;>
    simp_all

/-- **Golden bit identity of XOR Collatz:** `(h a).testBit k = xor (a.testBit k) (add3Carry a k)`. -/
theorem testBit_h (a k : ℕ) : (h a).testBit k = xor (a.testBit k) (add3Carry a k) := by
  unfold h
  rw [Nat.testBit_xor, testBit_three_mul_add_one]
  cases a.testBit k <;> cases (2 * a).testBit k <;> cases add3Carry a k <;> rfl

theorem add3Carry_one (a : ℕ) : add3Carry a 1 = a.testBit 0 := by
  unfold add3Carry maj
  have h2a0 : (2 * a).testBit 0 = false := by
    rw [Nat.testBit_zero]; simp [show (2 * a) % 2 = 0 by omega]
  rw [h2a0]
  cases a.testBit 0 <;> rfl

theorem add3Carry_succ_succ (a k : ℕ) :
    add3Carry a (k + 2) = maj (a.testBit (k + 1)) (a.testBit k) (add3Carry a (k + 1)) := by
  conv_lhs => unfold add3Carry
  have h2 : (2 * a).testBit (k + 1) = a.testBit k := by
    rw [Nat.testBit_succ]; simp
  rw [h2]

/-- Unified column transition for one shortcut step `S`: for ALL `a, k : ℕ`,
`a.testBit (k + 1) = xor ((S a).testBit k) (a.testBit 0 && add3Carry a (k + 1))`. -/
theorem testBit_succ_eq_xor_S (a k : ℕ) :
    a.testBit (k + 1) = xor ((S a).testBit k) (a.testBit 0 && add3Carry a (k + 1)) := by
  by_cases he : a % 2 = 0
  · have h0 : a.testBit 0 = false := by rw [Nat.testBit_zero]; simp [he]
    rw [S_even he, Nat.testBit_div_two, h0]
    simp
  · have ho : a % 2 = 1 := by omega
    have h0 : a.testBit 0 = true := by rw [Nat.testBit_zero]; simp [ho]
    rw [S_odd ho, Nat.testBit_div_two, testBit_h, h0]
    cases a.testBit (k + 1) <;> cases add3Carry a (k + 1) <;> rfl

/-- Vanishing of carries above `3a + 1`: if `3a + 1 < 2^k`, then `add3Carry a k = false`. -/
theorem add3Carry_eq_false_of_lt {a k : ℕ} (hlt : 3 * a + 1 < 2 ^ k) :
    add3Carry a k = false := by
  have hinv := add3_mod_invariant a k
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ k),
    Nat.mod_eq_of_lt (by omega : 2 * a < 2 ^ k),
    Nat.mod_eq_of_lt hlt] at hinv
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  cases hc : add3Carry a k
  · rfl
  · rw [hc] at hinv; simp at hinv; omega

/-! ## Section 2: Bitmask Packing, Rotation, and Column Automaton Soundness -/

/-- Pack the lowest `L` bits `f 0, ..., f (L - 1)` into a natural number `< 2^L`. -/
def packBits (L : ℕ) (f : ℕ → Bool) : ℕ :=
  ∑ i ∈ Finset.range L, if f i then 2 ^ i else 0

theorem packBits_lt (L : ℕ) (f : ℕ → Bool) : packBits L f < 2 ^ L := by
  induction L with
  | zero => simp [packBits]
  | succ L ih =>
    unfold packBits at ih ⊢
    rw [Finset.sum_range_succ, Nat.pow_succ]
    split_ifs <;> omega

theorem testBit_packBits (L : ℕ) (f : ℕ → Bool) (i : ℕ) :
    (packBits L f).testBit i = if i < L then f i else false := by
  induction L with
  | zero => simp [packBits]
  | succ L ih =>
    have hsplit : packBits (L + 1) f = packBits L f + (if f L then 1 else 0) * 2 ^ L := by
      unfold packBits
      rw [Finset.sum_range_succ]
      split_ifs <;> ring
    rw [hsplit]
    by_cases hilt : i < L
    · rw [testBit_add_mul_two_pow_lt hilt, ih]
      have hilt1 : i < L + 1 := by omega
      simp [hilt, hilt1]
    · have hge : L ≤ i := by omega
      rw [testBit_add_mul_two_pow_ge (packBits_lt L f) hge]
      by_cases heq : i = L
      · subst heq
        simp only [Nat.sub_self, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte]
        cases f i <;> decide
      · have hgt : 1 ≤ i - L := by omega
        have hnot : ¬ (i < L + 1) := by omega
        simp only [hnot, ↓reduceIte]
        have hlt2 : (if f L then 1 else 0) < 2 ^ (i - L) := by
          have : 2 ^ 1 ≤ 2 ^ (i - L) := Nat.pow_le_pow_right (by omega) hgt
          split_ifs <;> omega
        exact Nat.testBit_eq_false_of_lt hlt2

theorem packBits_eq_zero_iff (L : ℕ) (f : ℕ → Bool) :
    packBits L f = 0 ↔ ∀ i < L, f i = false := by
  constructor
  · intro h0 i hi
    have h := congr_arg (fun z => z.testBit i) h0
    rw [testBit_packBits, Nat.zero_testBit] at h
    simpa [hi] using h
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_packBits, Nat.zero_testBit]
    split_ifs with hi
    · exact hall i hi
    · rfl

/-- Computable popcount of the lowest `L` bits of `v`. -/
def popcountBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, v => popcountBits L v + if v.testBit L then 1 else 0

theorem popcountBits_packBits (L : ℕ) (f : ℕ → Bool) :
    popcountBits L (packBits L f) = ∑ i ∈ Finset.range L, if f i then 1 else 0 := by
  suffices ∀ m ≤ L, popcountBits m (packBits L f) = ∑ i ∈ Finset.range m, if f i then 1 else 0 by
    exact this L le_rfl
  intro m hm
  induction m with
  | zero => simp [popcountBits]
  | succ m ih =>
    unfold popcountBits
    rw [ih (by omega), Finset.sum_range_succ, testBit_packBits]
    have hlt : m < L := by omega
    simp [hlt]

/-- Right-rotate an `L`-bit integer `v` by 1 bit (`bit i` becomes `bit ((i + 1) % L)`). -/
def rotR (L v : ℕ) : ℕ :=
  (v / 2) ||| ((v % 2) * 2 ^ (L - 1))

theorem testBit_rotR {L v : ℕ} (hL : 1 ≤ L) (hv : v < 2 ^ L) (i : ℕ) :
    (rotR L v).testBit i = if i < L then v.testBit ((i + 1) % L) else false := by
  unfold rotR
  rw [Nat.testBit_or, Nat.testBit_div_two]
  have hterm : ((v % 2) * 2 ^ (L - 1)).testBit i =
      if i = L - 1 then v.testBit 0 else false := by
    have h0 : (0 + (v % 2) * 2 ^ (L - 1)).testBit i = ((v % 2) * 2 ^ (L - 1)).testBit i := by
      simp
    rw [← h0]
    by_cases hlt : i < L - 1
    · rw [testBit_add_mul_two_pow_lt hlt]
      simp [show i ≠ L - 1 by omega]
    · rw [testBit_add_mul_two_pow_ge (Nat.two_pow_pos (L - 1)) (by omega)]
      by_cases heq : i = L - 1
      · subst heq
        simp only [Nat.sub_self, ↓reduceIte, Nat.testBit_zero, Nat.mod_mod]
      · simp only [heq, ↓reduceIte]
        have hgt : 1 ≤ i - (L - 1) := by omega
        have hlt2 : v % 2 < 2 ^ (i - (L - 1)) := by
          have : 2 ^ 1 ≤ 2 ^ (i - (L - 1)) := Nat.pow_le_pow_right (by omega) hgt
          have : v % 2 < 2 := Nat.mod_lt _ (by omega)
          omega
        exact Nat.testBit_eq_false_of_lt hlt2
  rw [hterm]
  by_cases hi : i < L
  · simp only [hi, ↓reduceIte]
    by_cases hlast : i = L - 1
    · subst hlast
      have hgeL : L ≤ L - 1 + 1 := by omega
      have hfalse : v.testBit (L - 1 + 1) = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hgeL))
      have hmod : (L - 1 + 1) % L = 0 := by
        have : L - 1 + 1 = L := by omega
        rw [this, Nat.mod_self]
      rw [hfalse, hmod]
      simp
    · have hmod : (i + 1) % L = i + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      simp [hlast]
  · simp only [hi, ↓reduceIte]
    have hnotlast : i ≠ L - 1 := by omega
    have hfalse : v.testBit (i + 1) = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hnotlast, hfalse]

/-- One column step of the exact `2`-adic finite-state automaton (eq. (7) in Draft 1). -/
def stepCol (L pat : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let prevX := st.1
  let carry := st.2
  let rotX := rotR L prevX
  let curX := rotX ^^^ (pat &&& carry)
  let nextCarry := pat &&& ((curX &&& prevX) ||| (curX &&& carry) ||| (prevX &&& carry))
  (curX, nextCarry)

theorem stepCol_zero (L pat : ℕ) : stepCol L pat (0, 0) = (0, 0) := by
  unfold stepCol rotR
  simp

theorem stepCol_iterate_zero (L pat k : ℕ) : (stepCol L pat)^[k] (0, 0) = (0, 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, stepCol_zero]

/-- The `L`-bit shortcut parity pattern of an orbit starting at `x`. -/
def cyclePat (x L : ℕ) : ℕ :=
  packBits L (fun i => decide ((S^[i] x) % 2 = 1))

/-- Column `k` of the binary expansions `(S^[0] x, ..., S^[L-1] x)`. -/
def cycleColX (x L k : ℕ) : ℕ :=
  packBits L (fun i => (S^[i] x).testBit k)

/-- Carry vector entering column `k + 1` along `(S^[0] x, ..., S^[L-1] x)` (masked to odd steps). -/
def cycleColC (x L k : ℕ) : ℕ :=
  packBits L (fun i => decide ((S^[i] x) % 2 = 1) && add3Carry (S^[i] x) (k + 1))

theorem cyclePat_lt (x L : ℕ) : cyclePat x L < 2 ^ L :=
  packBits_lt L _

theorem popcountBits_cyclePat (x L : ℕ) :
    popcountBits L (cyclePat x L) = shortcutOddSteps x L := by
  unfold cyclePat
  rw [popcountBits_packBits]
  induction L with
  | zero => simp [shortcutOddSteps]
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [shortcutOddSteps]
    by_cases ho : (S^[L] x) % 2 = 1 <;> simp [ho]

theorem cycleCol_zero (x L : ℕ) :
    (cycleColX x L 0, cycleColC x L 0) = (cyclePat x L, cyclePat x L) := by
  apply Prod.ext
  · apply Nat.eq_of_testBit_eq
    intro i
    unfold cycleColX cyclePat
    rw [testBit_packBits, testBit_packBits]
    split_ifs with hi
    · rw [Nat.testBit_zero]
    · rfl
  · apply Nat.eq_of_testBit_eq
    intro i
    unfold cycleColC cyclePat
    rw [testBit_packBits, testBit_packBits]
    split_ifs with hi
    · rw [add3Carry_one, Nat.testBit_zero]
      cases decide ((S^[i] x) % 2 = 1) <;> rfl
    · rfl

/-- Exact column-to-column soundness: for any shortcut cycle `S^[L] x = x`,
`stepCol L (cyclePat x L)` advances `(cycleColX x L k, cycleColC x L k)` to column `k + 1`. -/
theorem stepCol_cycleCol {x L : ℕ} (hL : 1 ≤ L) (hcyc : S^[L] x = x) (k : ℕ) :
    stepCol L (cyclePat x L) (cycleColX x L k, cycleColC x L k) =
      (cycleColX x L (k + 1), cycleColC x L (k + 1)) := by
  have hSmod : ∀ i < L, S^[((i + 1) % L)] x = S (S^[i] x) := by
    intro i hi
    by_cases hlast : i + 1 = L
    · have h1 : S (S^[i] x) = S^[i + 1] x := (Function.iterate_succ_apply' S i x).symm
      rw [hlast, Nat.mod_self, Function.iterate_zero, id_eq, h1, hlast, hcyc]
    · rw [Nat.mod_eq_of_lt (by omega), Function.iterate_succ_apply']
  have hcur : (stepCol L (cyclePat x L) (cycleColX x L k, cycleColC x L k)).1 =
      cycleColX x L (k + 1) := by
    apply Nat.eq_of_testBit_eq
    intro i
    unfold stepCol cycleColX cycleColC cyclePat
    dsimp only
    rw [Nat.testBit_xor, Nat.testBit_and, testBit_rotR hL (packBits_lt L _),
      testBit_packBits, testBit_packBits, testBit_packBits]
    by_cases hi : i < L
    · have hmod_lt : (i + 1) % L < L := Nat.mod_lt _ (by omega)
      simp only [hi, ↓reduceIte, testBit_packBits, hmod_lt]
      rw [hSmod i hi]
      have hnext := testBit_succ_eq_xor_S (S^[i] x) k
      rw [Nat.testBit_zero] at hnext
      rw [hnext]
      cases decide ((S^[i] x) % 2 = 1) <;> cases add3Carry (S^[i] x) (k + 1) <;> rfl
    · simp only [hi, ↓reduceIte, testBit_packBits, Bool.and_false, Bool.xor_false]
  apply Prod.ext hcur
  apply Nat.eq_of_testBit_eq
  intro i
  unfold stepCol at hcur ⊢
  dsimp only at hcur ⊢
  rw [hcur]
  unfold cycleColX cycleColC cyclePat
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and,
    Nat.testBit_and, testBit_packBits, testBit_packBits, testBit_packBits, testBit_packBits,
    testBit_packBits]
  split_ifs with hi
  · rw [add3Carry_succ_succ]
    unfold maj
    cases decide ((S^[i] x) % 2 = 1) <;> cases (S^[i] x).testBit (k + 1) <;>
      cases (S^[i] x).testBit k <;> cases add3Carry (S^[i] x) (k + 1) <;> rfl
  · rfl

/-- Iterated automaton soundness: `(stepCol L (cyclePat x L))^[k]` produces column `k` exactly. -/
theorem stepCol_iterate_cycleCol {x L : ℕ} (hL : 1 ≤ L) (hcyc : S^[L] x = x) (k : ℕ) :
    (stepCol L (cyclePat x L))^[k] (cyclePat x L, cyclePat x L) =
      (cycleColX x L k, cycleColC x L k) := by
  induction k with
  | zero => simpa using (cycleCol_zero x L).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, stepCol_cycleCol hL hcyc k]

/-- Every genuine nonnegative integer shortcut cycle reaches automaton state `(0, 0)`. -/
theorem cycle_reaches_zero_col {x L : ℕ} (hL : 1 ≤ L) (hcyc : S^[L] x = x) :
    ∃ K : ℕ, (stepCol L (cyclePat x L))^[K] (cyclePat x L, cyclePat x L) = (0, 0) := by
  -- Pick `K = 3 + ∑ i < L, (S^[i] x)` so `3 * (S^[i] x) + 1 < 2^K` for every `i < L`.
  set M := ∑ i ∈ Finset.range L, S^[i] x
  refine ⟨3 + M, ?_⟩
  rw [stepCol_iterate_cycleCol hL hcyc]
  have hbound : ∀ i < L, 3 * S^[i] x + 1 < 2 ^ (3 + M) := by
    intro i hi
    have hle : S^[i] x ≤ M :=
      Finset.single_le_sum (f := fun j => S^[j] x) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hi)
    have hpow_ge : 8 * (M + 1) ≤ 2 ^ (3 + M) := by
      rw [pow_add]
      have h8 : 2 ^ 3 = 8 := by decide
      have hlt : M < 2 ^ M := Nat.lt_two_pow_self
      rw [h8]; omega
    omega
  apply Prod.ext
  · unfold cycleColX
    rw [packBits_eq_zero_iff]
    intro i hi
    have hlt := hbound i hi
    exact Nat.testBit_eq_false_of_lt (by omega)
  · unfold cycleColC
    rw [packBits_eq_zero_iff]
    intro i hi
    have hlt : 3 * S^[i] x + 1 < 2 ^ (3 + M + 1) := by
      have := hbound i hi
      rw [Nat.pow_succ]; omega
    rw [add3Carry_eq_false_of_lt hlt]
    simp

/-- Rotation invariance of `cyclePat`: shifting the starting element by `r` rotates `cyclePat`
right by `r` bits. -/
theorem cyclePat_shift {x L : ℕ} (hL : 1 ≤ L) (hcyc : S^[L] x = x) (r : ℕ) :
    cyclePat (S^[r] x) L = (rotR L)^[r] (cyclePat x L) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    apply Nat.eq_of_testBit_eq
    intro i
    unfold cyclePat
    rw [testBit_rotR hL (packBits_lt L _), testBit_packBits]
    by_cases hi : i < L
    · have hmod_lt : (i + 1) % L < L := Nat.mod_lt _ (by omega)
      simp only [hi, ↓reduceIte, testBit_packBits, hmod_lt]
      have hcyc_r : S^[L] (S^[r] x) = S^[r] x := by
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hcyc]
      have hEq : S^[i] (S (S^[r] x)) = S^[((i + 1) % L)] (S^[r] x) := by
        by_cases hlast : i + 1 = L
        · rw [hlast, Nat.mod_self, Function.iterate_zero, id_eq]
          rw [← Function.iterate_succ_apply, show i.succ = L from hlast, hcyc_r]
        · rw [Nat.mod_eq_of_lt (by omega), ← Function.iterate_succ_apply]
      rw [hEq]
    · simp only [hi, ↓reduceIte]

/-- If the automaton enters a periodic loop avoiding `(0, 0)`, then it NEVER reaches `(0, 0)`. -/
theorem stepCol_never_zero_of_loop {L pat k₁ k₂ : ℕ} (hlt : k₁ < k₂)
    (hloop : (stepCol L pat)^[k₁] (pat, pat) = (stepCol L pat)^[k₂] (pat, pat))
    (hne : ∀ k < k₂, (stepCol L pat)^[k] (pat, pat) ≠ (0, 0)) :
    ∀ k : ℕ, (stepCol L pat)^[k] (pat, pat) ≠ (0, 0) := by
  set d := k₂ - k₁
  have hd : 1 ≤ d := by omega
  have hper : ∀ m : ℕ, (stepCol L pat)^[k₁ + m * d] (pat, pat) =
      (stepCol L pat)^[k₁] (pat, pat) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : k₁ + (m + 1) * d = d + (k₁ + m * d) := by ring
      rw [h1, Function.iterate_add_apply, ih, ← Function.iterate_add_apply,
        show d + k₁ = k₂ by omega, ← hloop]
  intro k
  by_cases hk : k < k₂
  · exact hne k hk
  · set r := (k - k₁) % d
    set q := (k - k₁) / d
    have hsplit : k = r + (k₁ + q * d) := by
      have hdm : d * q + r = k - k₁ := Nat.div_add_mod (k - k₁) d
      have hcomm : q * d = d * q := Nat.mul_comm q d
      have : k₁ ≤ k := by omega
      omega
    rw [hsplit, Function.iterate_add_apply, hper q, ← Function.iterate_add_apply]
    have hrlt : r + k₁ < k₂ := by
      have := Nat.mod_lt (k - k₁) (by omega : 0 < d)
      omega
    exact hne (r + k₁) hrlt

/-- Uniqueness reconstruction: if `(stepCol L (cyclePat x L))^[K]` hits `(0, 0)`, then `x` is
uniquely determined by bit `0` of the first `K` automaton states. -/
theorem eq_reconstruct_of_zero_col {x L K : ℕ} (hL : 1 ≤ L) (hcyc : S^[L] x = x)
    (hzero : (stepCol L (cyclePat x L))^[K] (cyclePat x L, cyclePat x L) = (0, 0)) :
    x = packBits K (fun k => ((stepCol L (cyclePat x L))^[k] (cyclePat x L, cyclePat x L)).1.testBit 0) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_packBits]
  have hcol := stepCol_iterate_cycleCol hL hcyc k
  have h0L : 0 < L := by omega
  split_ifs with hk
  · rw [hcol]
    unfold cycleColX
    rw [testBit_packBits]
    simp [h0L]
  · have hge : K ≤ k := by omega
    have hsplit : k = (k - K) + K := by omega
    have hzero_k : (stepCol L (cyclePat x L))^[k] (cyclePat x L, cyclePat x L) = (0, 0) := by
      rw [hsplit, Function.iterate_add_apply, hzero, stepCol_iterate_zero]
    rw [hcol] at hzero_k
    have hx0 : cycleColX x L k = 0 := congr_arg Prod.fst hzero_k
    have hbit := congr_arg (fun z => z.testBit 0) hx0
    unfold cycleColX at hbit
    rw [testBit_packBits, Nat.zero_testBit] at hbit
    simpa [h0L] using hbit

/-! ## Section 3: Computable Pure-Kernel Witness Checker and Necklace Reduction -/

/-- Eager nonzero-checked column step: returns `none` if `st == (0, 0)`, otherwise forces
reduction of the successor coordinates so kernel thunk depth stays `O(1)`. -/
def stepColNonzero (L pat : ℕ) (st : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if st == (0, 0) then none
  else
    match stepCol L pat st with
    | (0, 0) => some (0, 0)
    | (0, b + 1) => some (0, b + 1)
    | (a + 1, 0) => some (a + 1, 0)
    | (a + 1, b + 1) => some (a + 1, b + 1)

theorem stepColNonzero_sound {L pat : ℕ} {st st' : ℕ × ℕ}
    (h : stepColNonzero L pat st = some st') :
    st ≠ (0, 0) ∧ st' = stepCol L pat st := by
  unfold stepColNonzero at h
  by_cases hz : (st == (0, 0)) = true
  · simp only [hz, ↓reduceIte] at h; cases h
  · have hne : st ≠ (0, 0) := by
      intro heq; rw [heq] at hz; simp at hz
    have hzf : (st == (0, 0)) = false := Bool.eq_false_iff.mpr hz
    simp only [hzf, Bool.false_eq_true, ↓reduceIte] at h
    rcases hstep : stepCol L pat st with ⟨a, b⟩
    rw [hstep] at h
    cases a <;> cases b <;> (simp only [Option.some.injEq] at h; exact ⟨hne, h.symm⟩)

/-- Binary-tree iteration of `stepColNonzero` for `2^d` steps (`O(d)` recursion depth). -/
def runColPow2 (L pat : ℕ) : ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, st => stepColNonzero L pat st
  | d + 1, st =>
    match runColPow2 L pat d st with
    | none => none
    | some mid => runColPow2 L pat d mid

theorem runColPow2_sound (L pat : ℕ) :
    ∀ (d : ℕ) (st st' : ℕ × ℕ), runColPow2 L pat d st = some st' →
      (∀ j < 2 ^ d, (stepCol L pat)^[j] st ≠ (0, 0)) ∧
      st' = (stepCol L pat)^[2 ^ d] st := by
  intro d
  induction d with
  | zero =>
    intro st st' h
    rcases stepColNonzero_sound h with ⟨hne, heq⟩
    refine ⟨fun j hj => ?_, by simpa using heq⟩
    have hj0 : j = 0 := by omega
    subst hj0
    exact hne
  | succ d ih =>
    intro st st' h
    unfold runColPow2 at h
    cases h1 : runColPow2 L pat d st with
    | none => rw [h1] at h; cases h
    | some mid =>
      rw [h1] at h
      rcases ih st mid h1 with ⟨hne1, hmid⟩
      rcases ih mid st' h with ⟨hne2, hfin⟩
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; ring
      refine ⟨fun j hj => ?_, ?_⟩
      · by_cases hlt : j < 2 ^ d
        · exact hne1 j hlt
        · have hsplit : j = (j - 2 ^ d) + 2 ^ d := by omega
          rw [hsplit, Function.iterate_add_apply, ← hmid]
          exact hne2 (j - 2 ^ d) (by omega)
      · rw [hfin, hmid, hpow, Function.iterate_add_apply]

/-- Binary-decomposed column runner for `n * 2^d` steps (`n < 2^fuel`, `O(fuel)` depth). -/
def runColAux (L pat : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, _, _, st => some st
  | fuel + 1, d, n, st =>
    if n = 0 then some st
    else if n % 2 = 1 then
      match runColPow2 L pat d st with
      | none => none
      | some mid => runColAux L pat fuel (d + 1) (n / 2) mid
    else
      runColAux L pat fuel (d + 1) (n / 2) st

theorem runColAux_sound (L pat : ℕ) :
    ∀ (fuel d n : ℕ) (st st' : ℕ × ℕ), n < 2 ^ fuel →
      runColAux L pat fuel d n st = some st' →
      (∀ j < n * 2 ^ d, (stepCol L pat)^[j] st ≠ (0, 0)) ∧
      st' = (stepCol L pat)^[n * 2 ^ d] st := by
  intro fuel
  induction fuel with
  | zero =>
    intro d n st st' hn h
    have hn0 : n = 0 := by omega
    subst hn0
    unfold runColAux at h
    injection h with heq
    exact ⟨fun j hj => by simp at hj, by simpa using heq.symm⟩
  | succ fuel ih =>
    intro d n st st' hn h
    unfold runColAux at h
    by_cases hn0 : n = 0
    · subst hn0
      simp only [↓reduceIte, Option.some.injEq] at h
      exact ⟨fun j hj => by simp at hj, by simpa using h.symm⟩
    · simp only [hn0, ↓reduceIte] at h
      have hhalf : n / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hn; omega
      by_cases ho : n % 2 = 1
      · simp only [ho, ↓reduceIte] at h
        cases h1 : runColPow2 L pat d st with
        | none => rw [h1] at h; cases h
        | some mid =>
          rw [h1] at h
          rcases runColPow2_sound L pat d st mid h1 with ⟨hne1, hmid⟩
          rcases ih (d + 1) (n / 2) mid st' hhalf h with ⟨hne2, hfin⟩
          have hmul : n * 2 ^ d = (n / 2) * 2 ^ (d + 1) + 2 ^ d := by
            have hn_split : n = 2 * (n / 2) + 1 := by omega
            conv_lhs => rw [hn_split]
            rw [Nat.pow_succ]
            ring
          refine ⟨fun j hj => ?_, ?_⟩
          · by_cases hlt : j < 2 ^ d
            · exact hne1 j hlt
            · have hsplit : j = (j - 2 ^ d) + 2 ^ d := by omega
              rw [hsplit, Function.iterate_add_apply, ← hmid]
              exact hne2 (j - 2 ^ d) (by omega)
          · rw [hfin, hmid, ← Function.iterate_add_apply, hmul]
      · simp only [ho, ↓reduceIte] at h
        have hmul : n * 2 ^ d = (n / 2) * 2 ^ (d + 1) := by
          have hn_split : n = 2 * (n / 2) := by omega
          conv_lhs => rw [hn_split]
          rw [Nat.pow_succ]
          ring
        rw [hmul]
        exact ih (d + 1) (n / 2) st st' hhalf h

/-- Pure-kernel witness checker in `O(log k2)` recursion depth for `k1 < k2 < 1024`. -/
def checkWitness (L pat k1 k2 : ℕ) : Bool :=
  decide (k1 < k2 ∧ k2 < 1024) &&
  match runColAux L pat 10 0 k1 (pat, pat) with
  | none => false
  | some st1 =>
    match runColAux L pat 10 0 (k2 - k1) st1 with
    | none => false
    | some st2 => st1 == st2

theorem checkWitness_sound {L pat k1 k2 : ℕ} (h : checkWitness L pat k1 k2 = true) :
    ∀ k : ℕ, (stepCol L pat)^[k] (pat, pat) ≠ (0, 0) := by
  unfold checkWitness at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hk12, hk2⟩, hmatch⟩
  cases h1 : runColAux L pat 10 0 k1 (pat, pat) with
  | none => rw [h1] at hmatch; cases hmatch
  | some st1 =>
    rw [h1] at hmatch
    dsimp only at hmatch
    cases h2 : runColAux L pat 10 0 (k2 - k1) st1 with
    | none => rw [h2] at hmatch; cases hmatch
    | some st2 =>
      rw [h2] at hmatch
      dsimp only at hmatch
      have heq : st1 = st2 := eq_of_beq hmatch
      rcases runColAux_sound L pat 10 0 k1 (pat, pat) st1 (by omega) h1 with ⟨hne1, hst1⟩
      rcases runColAux_sound L pat 10 0 (k2 - k1) st1 st2 (by omega) h2 with ⟨hne2, hst2⟩
      simp only [pow_zero, mul_one] at hne1 hst1 hne2 hst2
      have hloop : (stepCol L pat)^[k1] (pat, pat) = (stepCol L pat)^[k2] (pat, pat) := by
        rw [← hst1, heq, hst2, hst1, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      have hne : ∀ j < k2, (stepCol L pat)^[j] (pat, pat) ≠ (0, 0) := by
        intro j hj
        by_cases hlt : j < k1
        · exact hne1 j hlt
        · have hsplit : j = (j - k1) + k1 := by omega
          rw [hsplit, Function.iterate_add_apply, ← hst1]
          exact hne2 (j - k1) (by omega)
      exact stepCol_never_zero_of_loop hk12 hloop hne

/-- Canonical least rotation `(bestPat, bestR)` of `pat` under `rotR L`. -/
def minRotGo (L : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, bestP, bestR => (bestP, bestR)
  | rem + 1, r, cur, bestP, bestR =>
    let (bp, br) := if cur < bestP then (cur, r) else (bestP, bestR)
    minRotGo L rem (r + 1) (rotR L cur) bp br

def minRot (L pat : ℕ) : ℕ × ℕ :=
  minRotGo L L 0 pat pat 0

theorem minRotGo_spec (L pat : ℕ) :
    ∀ (rem r cur bestP bestR : ℕ),
      cur = (rotR L)^[r] pat →
      bestP = (rotR L)^[bestR] pat →
      (minRotGo L rem r cur bestP bestR).1 =
        (rotR L)^[(minRotGo L rem r cur bestP bestR).2] pat := by
  intro rem
  induction rem with
  | zero =>
    intro r cur bestP bestR _ hb
    exact hb
  | succ rem ih =>
    intro r cur bestP bestR hcur hb
    unfold minRotGo
    have hnext : rotR L cur = (rotR L)^[r + 1] pat := by
      rw [hcur, Function.iterate_succ_apply']
    split_ifs with hlt
    · exact ih (r + 1) (rotR L cur) cur r hnext hcur
    · exact ih (r + 1) (rotR L cur) bestP bestR hnext hb

theorem minRot_spec (L pat : ℕ) :
    (minRot L pat).1 = (rotR L)^[(minRot L pat).2] pat :=
  minRotGo_spec L pat L 0 pat pat 0 rfl rfl

/-- Binary-tree range checker verifying that every balanced `pat` in `[start, start + 2^d)`
maps under `minRot L` to either `alt` or a witness in `wits` (`O(d)` recursion depth). -/
def checkBalancedPow2 (L alt : ℕ) (wits : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → Bool
  | 0, pat =>
    if popcountBits L pat == L / 2 then
      let c := (minRot L pat).1
      (c == alt) || wits.any (fun w => w.1 == c)
    else true
  | d + 1, pat =>
    checkBalancedPow2 L alt wits d pat &&
    checkBalancedPow2 L alt wits d (pat + 2 ^ d)

theorem checkBalancedPow2_sound (L alt : ℕ) (wits : List (ℕ × ℕ × ℕ)) :
    ∀ (d start : ℕ), checkBalancedPow2 L alt wits d start = true →
      ∀ pat : ℕ, start ≤ pat → pat < start + 2 ^ d → popcountBits L pat = L / 2 →
        (minRot L pat).1 = alt ∨ ∃ w ∈ wits, w.1 = (minRot L pat).1 := by
  intro d
  induction d with
  | zero =>
    intro start h pat h1 h2 hpop
    have heq : pat = start := by omega
    subst heq
    unfold checkBalancedPow2 at h
    simp only [hpop, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq,
      List.any_eq_true] at h
    rcases h with halt | ⟨w, hw, hweq⟩
    · left; exact halt
    · right; exact ⟨w, hw, hweq⟩
  | succ d ih =>
    intro start h pat h1 h2 hpop
    unfold checkBalancedPow2 at h
    rw [Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; ring
    by_cases hlt : pat < start + 2 ^ d
    · exact ih start h.1 pat h1 hlt hpop
    · exact ih (start + 2 ^ d) h.2 pat (by omega) (by omega) hpop

/-- Reconstruct `x₀` from the first `3` columns of `stepCol L alt`. -/
def reconstruct3 (L alt : ℕ) : ℕ :=
  let s0 := (alt, alt)
  let s1 := stepCol L alt s0
  let s2 := stepCol L alt s1
  (if s0.1.testBit 0 then 1 else 0) +
  (if s1.1.testBit 0 then 2 else 0) +
  (if s2.1.testBit 0 then 4 else 0)

theorem reconstruct3_eq_packBits (L alt : ℕ) :
    reconstruct3 L alt =
      packBits 3 (fun k => ((stepCol L alt)^[k] (alt, alt)).1.testBit 0) := by
  unfold reconstruct3 packBits
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [zero_add, Function.iterate_zero, id_eq, Function.iterate_one, pow_zero, pow_one]
  rfl

/-- Master checker certifying all balanced cycles of length `L` are trivial (`{3, 6}`):
1. `alt` reaches `(0, 0)` at step `3` and reconstructs `3`.
2. Every witness `(p, k1, k2) ∈ wits` passes `checkWitness L p k1 k2`.
3. Every balanced `pat < 2^L` rotates to either `alt` or some `w ∈ wits`. -/
def checkLevel (L alt : ℕ) (wits : List (ℕ × ℕ × ℕ)) : Bool :=
  ((stepCol L alt)^[3] (alt, alt) == (0, 0)) &&
  (reconstruct3 L alt == 3) &&
  wits.all (fun w => checkWitness L w.1 w.2.1 w.2.2) &&
  checkBalancedPow2 L alt wits L 0

theorem S_iterate_in_three_six {x : ℕ} (hx : x = 3 ∨ x = 6) (t : ℕ) :
    S^[t] x = 3 ∨ S^[t] x = 6 := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h3 | h6
    · right; rw [h3, S_three]
    · left; rw [h6, S_six]

/-- Master soundness theorem: if `checkLevel L alt wits = true`, then EVERY balanced
shortcut cycle of length `L` lies in `{3, 6}`. -/
theorem checkLevel_sound {L alt : ℕ} {wits : List (ℕ × ℕ × ℕ)}
    (hL : 1 ≤ L) (hchk : checkLevel L alt wits = true)
    {x : ℕ} (hcyc : IsShortcutCycle x L) :
    x = 3 ∨ x = 6 := by
  unfold checkLevel at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨halt_zero, halt_rec⟩, hwits⟩, hrange⟩
  have hbal := (shortcutCycle_balanced hcyc).2.1
  have hpop : popcountBits L (cyclePat x L) = L / 2 := by
    rw [popcountBits_cyclePat]; omega
  have hcov := checkBalancedPow2_sound L alt wits L 0 hrange
    (cyclePat x L) (Nat.zero_le _) (by simpa using cyclePat_lt x L) hpop
  set r := (minRot L (cyclePat x L)).2
  set y := S^[r] x
  have hy_cyc : S^[L] y = y := by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hcyc.2.2]
  have hy_pat : cyclePat y L = (minRot L (cyclePat x L)).1 := by
    rw [cyclePat_shift hL hcyc.2.2 r, ← minRot_spec]
  rcases hcov with halt | ⟨w, hw_mem, hw_eq⟩
  · -- Canonical rotation is the alternating pattern `alt`, uniquely forcing `y = 3`.
    rw [halt] at hy_pat
    have hy3 : y = 3 := by
      have hrec := eq_reconstruct_of_zero_col hL hy_cyc (K := 3) (by rw [hy_pat]; exact halt_zero)
      rw [hy_pat, ← reconstruct3_eq_packBits, halt_rec] at hrec
      exact hrec
    -- Recover `x` from `y = S^[r] x` via `S^[m * L - r] y = x`.
    have hmul : ∀ m : ℕ, S^[m * L] x = x := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hcyc.2.2]
    have hr_le : r ≤ r * L := Nat.le_mul_of_pos_right r (by omega)
    have hx_eq : S^[r * L - r] y = x := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hr_le]
      exact hmul r
    rw [← hx_eq, hy3]
    exact S_iterate_in_three_six (Or.inl rfl) (r * L - r)
  · -- Canonical rotation matches an excluded witness `w ∈ wits`: contradiction!
    exfalso
    rcases cycle_reaches_zero_col hL hy_cyc with ⟨K, hK⟩
    rw [hy_pat, ← hw_eq] at hK
    have hnever := checkWitness_sound (hwits w hw_mem) K
    exact hnever hK

/-! ## Section 4: Pure-Kernel Witness Tables and Exclusion for `1 ≤ L ≤ 12` -/

def witnesses2 : List (ℕ × ℕ × ℕ) := []

def witnesses4 : List (ℕ × ℕ × ℕ) :=
  [(3, 1, 13)]

def witnesses6 : List (ℕ × ℕ × ℕ) :=
  [(7, 3, 45), (11, 1, 43), (13, 1, 22)]

def witnesses8 : List (ℕ × ℕ × ℕ) :=
  [(15, 3, 27), (23, 3, 43), (27, 3, 43), (29, 1, 41), (39, 1, 25),
   (43, 1, 41), (45, 1, 41), (51, 1, 13), (53, 1, 41)]

def witnesses10 : List (ℕ × ℕ × ℕ) :=
  [(31, 5, 315), (47, 3, 313), (55, 3, 313), (59, 3, 313), (61, 1, 311),
   (79, 4, 314), (87, 3, 213), (91, 3, 213), (93, 1, 71), (103, 3, 313),
   (107, 3, 38), (109, 1, 31), (115, 3, 313), (117, 3, 213), (121, 1, 311),
   (151, 1, 311), (155, 1, 311), (157, 1, 311), (167, 1, 311), (171, 1, 211),
   (173, 1, 211), (179, 1, 311), (181, 1, 106), (205, 1, 311), (213, 1, 211)]

def witnesses12 : List (ℕ × ℕ × ℕ) :=
  [(63, 5, 65), (95, 5, 89), (111, 5, 89), (119, 5, 89), (123, 5, 89),
   (125, 1, 85), (159, 4, 64), (175, 3, 87), (183, 3, 87), (187, 3, 87),
   (189, 1, 85), (207, 3, 63), (215, 3, 87), (219, 3, 87), (221, 1, 85),
   (231, 3, 63), (235, 3, 45), (237, 1, 85), (243, 3, 63), (245, 3, 87),
   (249, 1, 61), (287, 5, 89), (303, 4, 88), (311, 4, 88), (315, 4, 88),
   (317, 1, 85), (335, 4, 88), (343, 3, 255), (347, 3, 255), (349, 1, 253),
   (359, 3, 87), (363, 3, 255), (365, 1, 253), (371, 3, 87), (373, 3, 255),
   (377, 1, 85), (399, 3, 87), (407, 3, 45), (411, 3, 87), (413, 1, 85),
   (423, 3, 87), (427, 3, 255), (429, 1, 253), (435, 3, 87), (437, 3, 255),
   (441, 1, 85), (455, 3, 45), (459, 3, 87), (461, 1, 85), (467, 3, 87),
   (469, 1, 253), (473, 1, 85), (485, 3, 87), (489, 3, 87), (591, 1, 61),
   (599, 1, 85), (603, 1, 85), (605, 1, 85), (615, 1, 61), (619, 1, 85),
   (621, 1, 43), (627, 1, 61), (629, 1, 85), (663, 1, 85), (667, 1, 85),
   (669, 1, 85), (679, 1, 85), (683, 1, 253), (685, 1, 253), (691, 1, 85),
   (693, 1, 253), (715, 1, 43), (717, 1, 85), (723, 1, 85), (725, 1, 253),
   (819, 1, 13), (821, 1, 85), (845, 1, 22), (853, 1, 253)]

theorem level2_ok : checkLevel 2 1 witnesses2 = true := by decide
theorem level4_ok : checkLevel 4 5 witnesses4 = true := by decide
theorem level6_ok : checkLevel 6 21 witnesses6 = true := by decide
theorem level8_ok : checkLevel 8 85 witnesses8 = true := by decide
theorem level10_ok : checkLevel 10 341 witnesses10 = true := by decide
theorem level12_ok : checkLevel 12 1365 witnesses12 = true := by decide

/-- **Pure-kernel short-cycle exclusion (shortcut form, `1 ≤ L ≤ 12`):**
Every positive shortcut cycle of `S` with length `L ≤ 12` (arbitrary element magnitude)
satisfies `x = 3 ∨ x = 6`. -/
theorem no_nontrivial_shortcut_cycle_le_12 {x L : ℕ} (hcyc : IsShortcutCycle x L) (hL : L ≤ 12) :
    x = 3 ∨ x = 6 := by
  have hbal := (shortcutCycle_balanced hcyc).2.1
  have hL1 := hcyc.2.1
  have heven : L = 2 ∨ L = 4 ∨ L = 6 ∨ L = 8 ∨ L = 10 ∨ L = 12 := by omega
  rcases heven with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkLevel_sound (by omega) level2_ok hcyc
  · exact checkLevel_sound (by omega) level4_ok hcyc
  · exact checkLevel_sound (by omega) level6_ok hcyc
  · exact checkLevel_sound (by omega) level8_ok hcyc
  · exact checkLevel_sound (by omega) level10_ok hcyc
  · exact checkLevel_sound (by omega) level12_ok hcyc

/-- **Pure-kernel short-cycle exclusion (plain form, `1 ≤ p ≤ 18`):**
Every positive cycle `IsCycle x p` of `T` with period `p ≤ 18` (arbitrary element magnitude)
lies in the trivial `3`-cycle `3 → 12 → 6 → 3`. -/
theorem no_nontrivial_cycle_le_18 {x p : ℕ} (hc : IsCycle x p) (hp : p ≤ 18) :
    InTrivialLoop x := by
  rcases exists_shortcutCycle_of_cycle hc with ⟨r, hr, L, hsc, h3L⟩
  have hL12 : L ≤ 12 := by omega
  have hy := no_nontrivial_shortcut_cycle_le_12 hsc hL12
  have hy_loop : InTrivialLoop (T^[r] x) := by
    rcases hy with h3 | h6
    · exact Or.inl h3
    · exact Or.inr (Or.inr h6)
  have hx_eq : T^[p - r] (T^[r] x) = x := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    exact hc.2.2
  rw [← hx_eq]
  exact T_iterate_inTrivialLoop hy_loop (p - r)

end XorCollatz
