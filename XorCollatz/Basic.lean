/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XorCollatz.Defs

/-!
# Basic Bitwise and Iteration Lemmas for `XorCollatz`

Legacy toolkit importing XorCollatz.Defs, which depends on Mathlib. Only the legacy Parity and Walk modules depend on this file.

* iteration identities for `Nat.repeat` (peeling the first step, composing runs);
* the block decomposition `(2^i a + b) ⊕ (2^i c + d) = 2^i (a ⊕ c) + (b ⊕ d)` for
  `b, d < 2^i`, and its analogue for the bitwise and-not;
* the carry identity `(A ⊕ B) + B = A + 2 (B & ¬A)`;
* bit-length characterisations through `Nat.log2`.
-/

@[expose] public section

namespace XorCollatz

/-! ### Iteration -/

theorem repeat_succ' {α : Type} (f : α → α) (n : Nat) (a : α) :
    Nat.repeat f (n + 1) a = Nat.repeat f n (f a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    show f (Nat.repeat f (n + 1) a) = f (Nat.repeat f n (f a))
    rw [ih]

theorem repeat_add {α : Type} (f : α → α) (m n : Nat) (a : α) :
    Nat.repeat f (m + n) a = Nat.repeat f m (Nat.repeat f n a) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.add_right_comm m 1 n]
    show f (Nat.repeat f (m + n) a) = f (Nat.repeat f m (Nat.repeat f n a))
    rw [ih]

theorem repeat_zero {α : Type} (f : α → α) (a : α) : Nat.repeat f 0 a = a := rfl

theorem repeat_succ {α : Type} (f : α → α) (n : Nat) (a : α) :
    Nat.repeat f (n + 1) a = f (Nat.repeat f n a) := rfl

theorem repeat_mul_fixed {α : Type} (f : α → α) (p : Nat) (x : α) (hx : Nat.repeat f p x = x) :
    ∀ c, Nat.repeat f (p * c) x = x := by
  intro c
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_add, Nat.mul_one, repeat_add, hx, ih]

/-! ### Bitwise and-not -/

theorem testBit_andNot (b a j : Nat) :
    (andNot b a).testBit j = (b.testBit j && !a.testBit j) := by
  unfold andNot
  exact Nat.testBit_bitwise rfl b a j

theorem andNot_le (b a : Nat) : andNot b a ≤ b := by
  apply Nat.le_of_testBit
  intro i hi
  rw [testBit_andNot] at hi
  simp only [Bool.and_eq_true] at hi
  exact hi.1

theorem andNot_zero_left (a : Nat) : andNot 0 a = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_andNot, Nat.zero_testBit, Bool.false_and]

theorem andNot_zero_right (b : Nat) : andNot b 0 = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_andNot, Nat.zero_testBit, Bool.not_false, Bool.and_true]

theorem andNot_self (b : Nat) : andNot b b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_andNot, Nat.zero_testBit]
  cases b.testBit i <;> rfl

/-! ### Block decomposition of bitwise operations -/

theorem xor_block (i a b c d : Nat) (hb : b < 2 ^ i) (hd : d < 2 ^ i) :
    (2 ^ i * a + b) ^^^ (2 ^ i * c + d) = 2 ^ i * (a ^^^ c) + (b ^^^ d) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hbd : b ^^^ d < 2 ^ i := Nat.xor_lt_two_pow hb hd
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul_add _ hd,
    Nat.testBit_two_pow_mul_add _ hbd]
  by_cases hj : j < i <;> simp [hj, Nat.testBit_xor]

theorem andNot_block (i a b c d : Nat) (hb : b < 2 ^ i) (hd : d < 2 ^ i) :
    andNot (2 ^ i * a + b) (2 ^ i * c + d) = 2 ^ i * andNot a c + andNot b d := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hbd : andNot b d < 2 ^ i := Nat.lt_of_le_of_lt (andNot_le b d) hb
  rw [testBit_andNot, Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul_add _ hd,
    Nat.testBit_two_pow_mul_add _ hbd]
  by_cases hj : j < i <;> simp [hj, testBit_andNot]

theorem xor_block2 (a b c d : Nat) (hb : b < 2) (hd : d < 2) :
    (2 * a + b) ^^^ (2 * c + d) = 2 * (a ^^^ c) + (b ^^^ d) := xor_block 1 a b c d hb hd

theorem xor_block4 (a b c d : Nat) (hb : b < 4) (hd : d < 4) :
    (4 * a + b) ^^^ (4 * c + d) = 4 * (a ^^^ c) + (b ^^^ d) := xor_block 2 a b c d hb hd

theorem xor_block16 (a b c d : Nat) (hb : b < 16) (hd : d < 16) :
    (16 * a + b) ^^^ (16 * c + d) = 16 * (a ^^^ c) + (b ^^^ d) := xor_block 4 a b c d hb hd

/-- Multiplication by a power of two distributes over `⊕`. -/
theorem two_pow_mul_xor (i a c : Nat) : 2 ^ i * (a ^^^ c) = (2 ^ i * a) ^^^ (2 ^ i * c) := by
  have := xor_block i a 0 c 0 (Nat.two_pow_pos i) (Nat.two_pow_pos i)
  rw [Nat.add_zero, Nat.add_zero, Nat.zero_xor, Nat.add_zero] at this
  exact this.symm

/-- A disjoint sum is an exclusive OR. -/
theorem add_eq_xor_of_lt (i a b : Nat) (hb : b < 2 ^ i) : 2 ^ i * a + b = (2 ^ i * a) ^^^ b := by
  have := xor_block i a 0 0 b (Nat.two_pow_pos i) hb
  rw [Nat.add_zero, Nat.mul_zero, Nat.zero_add, Nat.xor_zero, Nat.zero_xor] at this
  exact this.symm

theorem two_mul_xor (a c : Nat) : 2 * (a ^^^ c) = (2 * a) ^^^ (2 * c) := two_pow_mul_xor 1 a c

theorem xor_one_of_even (x : Nat) (hx : x % 2 = 0) : x ^^^ 1 = x + 1 := by
  have h1 : x = 2 * (x / 2) := by omega
  have := add_eq_xor_of_lt 1 (x / 2) 1 (by decide)
  rw [Nat.pow_one] at this
  rw [h1, ← this]

/-- Splitting off the lowest binary digit. -/
theorem xor_split (a c : Nat) :
    a ^^^ c = 2 * ((a / 2) ^^^ (c / 2)) + ((a % 2) ^^^ (c % 2)) := by
  have ha : a = 2 * (a / 2) + a % 2 := by omega
  have hc : c = 2 * (c / 2) + c % 2 := by omega
  conv => lhs; rw [ha, hc]
  rw [xor_block2 _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]

theorem andNot_split (b a : Nat) :
    andNot b a = 2 * andNot (b / 2) (a / 2) + andNot (b % 2) (a % 2) := by
  have hb : b = 2 * (b / 2) + b % 2 := by omega
  have ha : a = 2 * (a / 2) + a % 2 := by omega
  conv => lhs; rw [hb, ha]
  exact andNot_block 1 _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

theorem xor_bits (x y : Nat) (hx : x < 2) (hy : y < 2) : x ^^^ y = (x + y) % 2 := by
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;>
    rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;> decide

theorem xor_mod_two (a c : Nat) : (a ^^^ c) % 2 = (a % 2 + c % 2) % 2 := by
  rw [xor_split a c, xor_bits _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  omega

/-! ### The carry identity -/

theorem carry_bits (x y : Nat) (hx : x < 2) (hy : y < 2) :
    (x ^^^ y) + y = x + 2 * andNot y x := by
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;>
    rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;>
    simp only [andNot_zero_left, andNot_zero_right, andNot_self] <;> decide

/-- `(A ⊕ B) + B = A + 2 (B & ¬A)` for all natural numbers `A, B`. -/
theorem xor_add_eq (A B : Nat) : (A ^^^ B) + B = A + 2 * andNot B A := by
  by_cases h0 : A + B = 0
  · have hA : A = 0 := by omega
    have hB : B = 0 := by omega
    subst hA; subst hB
    rw [andNot_zero_left]; rfl
  · have ih := xor_add_eq (A / 2) (B / 2)
    rw [xor_split A B, andNot_split B A]
    have bits := carry_bits (A % 2) (B % 2) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    omega
termination_by A + B
decreasing_by omega

/-! ### Bit length -/

theorem bitLength_eq {n L : Nat} (h1 : 2 ^ L ≤ n) (h2 : n < 2 ^ (L + 1)) :
    bitLength n = L + 1 := by
  have hn : n ≠ 0 := by have := Nat.two_pow_pos L; omega
  unfold bitLength
  rw [(Nat.log2_eq_iff hn).2 ⟨h1, h2⟩]

theorem bitLength_spec {n : Nat} (hn : 1 ≤ n) :
    2 ^ (bitLength n - 1) ≤ n ∧ n < 2 ^ bitLength n := by
  unfold bitLength
  refine ⟨?_, Nat.lt_log2_self⟩
  rw [Nat.add_sub_cancel]
  exact Nat.log2_self_le (by omega)

theorem bitLength_pos (n : Nat) : 1 ≤ bitLength n := by unfold bitLength; omega

theorem lt_two_pow_bitLength (n : Nat) : n < 2 ^ bitLength n := Nat.lt_log2_self

theorem bitLength_le_of_lt {n L : Nat} (hn : 1 ≤ n) (h : n < 2 ^ L) : bitLength n ≤ L := by
  have := (bitLength_spec hn).1
  have hlt : 2 ^ (bitLength n - 1) < 2 ^ L := Nat.lt_of_le_of_lt this h
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 hlt
  have := bitLength_pos n
  omega

/-! ### The `11`-regime through an explicit exponent -/

theorem regime_of {x L : Nat} (h1 : 3 * 2 ^ L ≤ x) (h2 : x < 2 ^ (L + 2)) :
    InRegime11 x ∧ bitLength x = L + 2 := by
  have hp : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ]; omega
  have hb : bitLength x = L + 2 := bitLength_eq (by omega) h2
  have hpos := Nat.two_pow_pos L
  refine ⟨⟨by omega, ?_, ?_⟩, hb⟩
  · rw [hb]; simpa using h1
  · rw [hb]; exact h2

theorem regime_iff (x : Nat) :
    InRegime11 x ↔ 3 * 2 ^ (bitLength x - 2) ≤ x ∧ x < 2 ^ (bitLength x - 2 + 2) := by
  constructor
  · rintro ⟨h3, h1, h2⟩
    refine ⟨h1, ?_⟩
    have hb : 2 ≤ bitLength x := by
      by_cases hc : bitLength x ≤ 1
      · have : x < 2 ^ 1 := Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) hc)
        simp at this; omega
      · omega
    rw [Nat.sub_add_cancel hb]; exact h2
  · rintro ⟨h1, h2⟩
    exact (regime_of h1 h2).1

theorem regime_bounds {x : Nat} (hx : InRegime11 x) :
    3 * 2 ^ (bitLength x - 2) ≤ x ∧ x < 4 * 2 ^ (bitLength x - 2) ∧ 2 ≤ bitLength x := by
  have h := (regime_iff x).1 hx
  have hb : 2 ≤ bitLength x := by
    rcases hx with ⟨h3, _, h2⟩
    by_cases hc : bitLength x ≤ 1
    · have : x < 2 ^ 1 := Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) hc)
      simp at this; omega
    · omega
  refine ⟨h.1, ?_, hb⟩
  have := h.2
  rw [Nat.pow_add] at this
  simpa [Nat.mul_comm] using this

end XorCollatz
