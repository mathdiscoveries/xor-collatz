/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Function.Iterate

import Mathlib.Tactic

/-!
# Core Definitions and Foundational Lemmas for `XorCollatz`

Formalizes the core definitions, basic arithmetic/bit-length toolkit, and open conjecture
statement for the XOR Collatz map (`xor-collatz`, S01):

1. Odd branch `h(n) = (3n + 1) ⊕ 2n`, plain map `T(n)`, and shortcut map `S(n)`.
2. Binary bit length `bitLen(n) = ⌊log₂ n⌋ + 1` (for `n ≥ 1`, `0` at `0`) and its equivalence
   with power-of-two bounds `2^(L - 1) ≤ n < 2^L` and top-bit tests.
3. The `11`-prefix regime `in11Regime`, the trivial 3-cycle `InTrivialLoop` (`{3, 12, 6}`),
   plain/shortcut cycle predicates `IsCycle` / `IsShortcutCycle`, and the open conjectures
   `XorCollatzConjecture` and `NoNontrivialCyclesConjecture` (stated faithfully, NOT assumed).
-/

@[expose] public section

namespace XorCollatz

/-! ## Section 1: Core Definitions and Open Conjectures -/

/-- The odd branch of the XOR Collatz map: `h(n) = (3n + 1) ⊕ (2n)`. -/
def h (n : ℕ) : ℕ :=
  (3 * n + 1) ^^^ (2 * n)

/-- One plain step of the XOR Collatz map `T`: halve even `n`, apply `h` to odd `n`. -/
def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else h n

/-- One shortcut step `S`: halve even `n`, and send odd `n` to `h(n) / 2`. -/
def S (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else h n / 2

/-- Binary bit length `ℓ(n) = ⌊log₂ n⌋ + 1` for `n ≥ 1`, and `0` for `n = 0`. -/
def bitLen (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.log2 n + 1

/-- An integer `x ≥ 3` lies in the `11`-regime when its two most significant binary digits
are `11`, equivalently `3 · 2^(ℓ(x) - 2) ≤ x < 2^(ℓ(x))`. -/
def in11Regime (x : ℕ) : Prop :=
  3 ≤ x ∧ 3 * 2 ^ (bitLen x - 2) ≤ x ∧ x < 2 ^ bitLen x

instance instDecidablePredIn11Regime : DecidablePred in11Regime :=
  fun x => inferInstanceAs (Decidable (3 ≤ x ∧ 3 * 2 ^ (bitLen x - 2) ≤ x ∧ x < 2 ^ bitLen x))

/-- Membership in the trivial `3`-cycle `3 → 12 → 6 → 3`. -/
def InTrivialLoop (n : ℕ) : Prop :=
  n = 3 ∨ n = 12 ∨ n = 6

instance instDecidablePredInTrivialLoop : DecidablePred InTrivialLoop :=
  fun n => inferInstanceAs (Decidable (n = 3 ∨ n = 12 ∨ n = 6))

/-- A positive integer `x ≥ 1` lies on a plain `T`-cycle of period `p ≥ 1`. -/
def IsCycle (x p : ℕ) : Prop :=
  1 ≤ x ∧ 1 ≤ p ∧ T^[p] x = x

/-- A positive integer `x ≥ 1` lies on a shortcut `S`-cycle of period `L ≥ 1`. -/
def IsShortcutCycle (x L : ℕ) : Prop :=
  1 ≤ x ∧ 1 ≤ L ∧ S^[L] x = x

/-- `n` eventually reaches `3` under plain iteration of `T`. -/
def ReachesThree (n : ℕ) : Prop :=
  ∃ t : ℕ, T^[t] n = 3

/-- **Open Conjecture (`xor-collatz`, S01, Conj. 8 part 1):** every integer `n ≥ 1` eventually
reaches `3` under repeated iteration of `T`. Stated faithfully; NOT claimed proved. -/
def XorCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ReachesThree n

/-- **Open Problem (Conj. 8 part 2):** every positive cycle of `T` lies in the trivial loop
`3 → 12 → 6 → 3`. Stated faithfully; NOT claimed proved. -/
def NoNontrivialCyclesConjecture : Prop :=
  ∀ x p : ℕ, IsCycle x p → InTrivialLoop x

/-! ## Section 2: Bit-Length Toolkit -/

theorem bitLen_zero : bitLen 0 = 0 := rfl

theorem bitLen_of_pos {n : ℕ} (hn : 1 ≤ n) : bitLen n = Nat.log2 n + 1 := by
  unfold bitLen
  have hne : n ≠ 0 := by omega
  simp [hne]

theorem bitLen_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ bitLen n := by
  rw [bitLen_of_pos hn]
  omega

theorem bitLen_one : bitLen 1 = 1 := by
  decide

theorem bitLen_three : bitLen 3 = 2 := by
  decide

theorem two_pow_pred_bitLen_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ (bitLen n - 1) ≤ n := by
  rw [bitLen_of_pos hn]
  simp only [Nat.add_sub_cancel]
  exact Nat.log2_self_le (by omega)

theorem lt_two_pow_bitLen {n : ℕ} (hn : 1 ≤ n) : n < 2 ^ bitLen n := by
  rw [bitLen_of_pos hn]
  have hne : n ≠ 0 := by omega
  have hlt : Nat.log2 n < Nat.log2 n + 1 := Nat.lt_succ_self _
  exact (Nat.log2_lt hne).mp hlt

theorem bitLen_eq_iff {n L : ℕ} (hn : 1 ≤ n) :
    bitLen n = L ↔ 1 ≤ L ∧ 2 ^ (L - 1) ≤ n ∧ n < 2 ^ L := by
  constructor
  · rintro rfl
    exact ⟨bitLen_pos hn, two_pow_pred_bitLen_le hn, lt_two_pow_bitLen hn⟩
  · rintro ⟨hL, hlo, hhi⟩
    have h1 : 2 ^ (bitLen n - 1) ≤ n := two_pow_pred_bitLen_le hn
    have h2 : n < 2 ^ bitLen n := lt_two_pow_bitLen hn
    have hlt1 : bitLen n - 1 < L := by
      by_contra hge
      push Not at hge
      have : 2 ^ L ≤ 2 ^ (bitLen n - 1) := Nat.pow_le_pow_right (by omega) hge
      omega
    have hlt2 : L - 1 < bitLen n := by
      by_contra hge
      push Not at hge
      have : 2 ^ bitLen n ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by omega) hge
      omega
    have hp : 1 ≤ bitLen n := bitLen_pos hn
    omega

theorem bitLen_le_iff {n L : ℕ} (hn : 1 ≤ n) :
    bitLen n ≤ L ↔ n < 2 ^ L := by
  constructor
  · intro hle
    exact lt_of_lt_of_le (lt_two_pow_bitLen hn) (Nat.pow_le_pow_right (by omega) hle)
  · intro hlt
    have hlo : 2 ^ (bitLen n - 1) ≤ n := two_pow_pred_bitLen_le hn
    have hlt' : 2 ^ (bitLen n - 1) < 2 ^ L := lt_of_le_of_lt hlo hlt
    have h1 : bitLen n - 1 < L := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt'
    have hp : 1 ≤ bitLen n := bitLen_pos hn
    omega

theorem le_bitLen_iff {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) :
    L ≤ bitLen n ↔ 2 ^ (L - 1) ≤ n := by
  constructor
  · intro hle
    exact le_trans (Nat.pow_le_pow_right (by omega) (by omega : L - 1 ≤ bitLen n - 1))
      (two_pow_pred_bitLen_le hn)
  · intro hle
    have hhi : n < 2 ^ bitLen n := lt_two_pow_bitLen hn
    have hlt : 2 ^ (L - 1) < 2 ^ bitLen n := lt_of_le_of_lt hle hhi
    have h1 : L - 1 < bitLen n := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
    omega

theorem bitLen_mono {a b : ℕ} (hab : a ≤ b) : bitLen a ≤ bitLen b := by
  by_cases ha : a = 0
  · subst ha; simp [bitLen_zero]
  · have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    rw [bitLen_le_iff ha1]
    exact lt_of_le_of_lt hab (lt_two_pow_bitLen hb1)

theorem lt_of_bitLen_lt {a b : ℕ} (h : bitLen a < bitLen b) : a < b := by
  by_contra hge
  push Not at hge
  have := bitLen_mono hge
  omega

theorem bitLen_div_two {n : ℕ} (hn : 2 ≤ n) : bitLen (n / 2) = bitLen n - 1 := by
  have h1 : 1 ≤ n := by omega
  have h2 : 1 ≤ n / 2 := by omega
  have hL : 2 ≤ bitLen n := by
    rw [le_bitLen_iff h1 (by omega)]
    omega
  rw [bitLen_eq_iff h2]
  have hlo : 2 ^ (bitLen n - 1) ≤ n := two_pow_pred_bitLen_le h1
  have hhi : n < 2 ^ bitLen n := lt_two_pow_bitLen h1
  have hpow1 : 2 ^ (bitLen n - 1) = 2 * 2 ^ (bitLen n - 1 - 1) := by
    have heq : bitLen n - 1 = (bitLen n - 1 - 1) + 1 := by omega
    conv_lhs => rw [heq, Nat.pow_succ]
    ring
  have hpow2 : 2 ^ bitLen n = 2 * 2 ^ (bitLen n - 1) := by
    have heq : bitLen n = (bitLen n - 1) + 1 := by omega
    conv_lhs => rw [heq, Nat.pow_succ]
    ring
  refine ⟨by omega, ?_, ?_⟩
  · omega
  · omega

theorem bitLen_two_mul {n : ℕ} (hn : 1 ≤ n) : bitLen (2 * n) = bitLen n + 1 := by
  have h2n : 2 ≤ 2 * n := by omega
  have hdiv := bitLen_div_two h2n
  have hsimp : 2 * n / 2 = n := by omega
  rw [hsimp] at hdiv
  have hp : 1 ≤ bitLen (2 * n) := bitLen_pos (by omega)
  omega

theorem bitLen_pow_two (k : ℕ) : bitLen (2 ^ k) = k + 1 := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [bitLen_eq_iff hpos]
  refine ⟨by omega, by simp, ?_⟩
  rw [Nat.pow_succ]
  omega

theorem testBit_top_of_bitLen {n : ℕ} (hn : 1 ≤ n) :
    n.testBit (bitLen n - 1) = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hlo : 2 ^ (bitLen n - 1) ≤ n := two_pow_pred_bitLen_le hn
  have hhi : n < 2 ^ bitLen n := lt_two_pow_bitLen hn
  have hp : 1 ≤ bitLen n := bitLen_pos hn
  have hpow : 2 ^ bitLen n = 2 * 2 ^ (bitLen n - 1) := by
    have heq : bitLen n = (bitLen n - 1) + 1 := by omega
    conv_lhs => rw [heq, Nat.pow_succ]
    ring
  have hdiv : n / 2 ^ (bitLen n - 1) = 1 := by
    have hpos : 0 < 2 ^ (bitLen n - 1) := Nat.two_pow_pos _
    have h1 : 1 ≤ n / 2 ^ (bitLen n - 1) := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    have h2 : n / 2 ^ (bitLen n - 1) < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
    omega
  simp [hdiv]

theorem testBit_eq_false_of_ge_bitLen {n k : ℕ} (hk : bitLen n ≤ k) :
    n.testBit k = false := by
  by_cases hn : n = 0
  · subst hn; simp
  · have h1 : 1 ≤ n := by omega
    have hlt : n < 2 ^ k := (bitLen_le_iff h1).mp hk
    exact Nat.testBit_eq_false_of_lt hlt

theorem testBit_lt_of_eq_true {n k : ℕ} (hk : n.testBit k = true) :
    k < bitLen n := by
  by_contra hge
  push Not at hge
  have := testBit_eq_false_of_ge_bitLen hge
  rw [this] at hk
  cases hk

theorem two_pow_le_of_testBit {n k : ℕ} (hk : n.testBit k = true) :
    2 ^ k ≤ n := by
  by_contra hlt
  push Not at hlt
  have := Nat.testBit_eq_false_of_lt hlt
  rw [this] at hk
  cases hk

/-! ## Section 3: Basic Properties of `h`, `T`, `S`, and the `3`-Cycle -/

theorem h_even_of_odd {n : ℕ} (hn : n % 2 = 1) : h n % 2 = 0 := by
  unfold h
  have hbit : ((3 * n + 1) ^^^ (2 * n)).testBit 0 = false := by
    rw [Nat.testBit_xor]
    have h1 : (3 * n + 1).testBit 0 = false := by
      rw [Nat.testBit_zero]
      simp [show (3 * n + 1) % 2 = 0 by omega]
    have h2 : (2 * n).testBit 0 = false := by
      rw [Nat.testBit_zero]
      simp [show (2 * n) % 2 = 0 by omega]
    simp [h1, h2]
  rw [Nat.testBit_zero] at hbit
  simp only [decide_eq_false_iff_not] at hbit
  omega

theorem T_even {n : ℕ} (hn : n % 2 = 0) : T n = n / 2 := by
  unfold T; simp [hn]

theorem T_odd {n : ℕ} (hn : n % 2 = 1) : T n = h n := by
  unfold T
  have hne : n % 2 ≠ 0 := by omega
  simp [hne]

theorem S_even {n : ℕ} (hn : n % 2 = 0) : S n = n / 2 := by
  unfold S; simp [hn]

theorem S_odd {n : ℕ} (hn : n % 2 = 1) : S n = h n / 2 := by
  unfold S
  have hne : n % 2 ≠ 0 := by omega
  simp [hne]

theorem S_eq_T_of_even {n : ℕ} (hn : n % 2 = 0) : S n = T n := by
  rw [S_even hn, T_even hn]

theorem S_eq_T_two_of_odd {n : ℕ} (hn : n % 2 = 1) : S n = T (T n) := by
  rw [S_odd hn, T_odd hn, T_even (h_even_of_odd hn)]

theorem eq_of_xor_eq_zero {a b : ℕ} (h0 : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hb : (a ^^^ b).testBit i = false := by rw [h0]; simp
  rw [Nat.testBit_xor] at hb
  cases ha : a.testBit i <;> cases hbb : b.testBit i <;> simp_all

theorem h_pos_of_odd {n : ℕ} (hn : n % 2 = 1) : 1 ≤ h n := by
  by_contra h0
  have hzero : h n = 0 := by omega
  unfold h at hzero
  have heq : 3 * n + 1 = 2 * n := eq_of_xor_eq_zero hzero
  omega

theorem T_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ T n := by
  by_cases he : n % 2 = 0
  · rw [T_even he]; omega
  · have ho : n % 2 = 1 := by omega
    rw [T_odd ho]
    exact h_pos_of_odd ho

theorem T_iterate_pos {n : ℕ} (hn : 1 ≤ n) (t : ℕ) : 1 ≤ T^[t] n := by
  induction t with
  | zero => exact hn
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact T_pos ih

theorem S_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ S n := by
  by_cases he : n % 2 = 0
  · rw [S_eq_T_of_even he]; exact T_pos hn
  · have ho : n % 2 = 1 := by omega
    rw [S_eq_T_two_of_odd ho]
    exact T_pos (T_pos hn)

theorem S_iterate_pos {n : ℕ} (hn : 1 ≤ n) (t : ℕ) : 1 ≤ S^[t] n := by
  induction t with
  | zero => exact hn
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact S_pos ih

/-- The trivial `3`-cycle `3 → 12 → 6 → 3`. -/
theorem T_three : T 3 = 12 := by decide
theorem T_twelve : T 12 = 6 := by decide
theorem T_six : T 6 = 3 := by decide
theorem T_cycle_three : T^[3] 3 = 3 := by decide
theorem isCycle_three : IsCycle 3 3 := ⟨by omega, by omega, T_cycle_three⟩
theorem S_three : S 3 = 6 := by decide
theorem S_six : S 6 = 3 := by decide
theorem S_cycle_three : S^[2] 3 = 3 := by decide
theorem isShortcutCycle_three : IsShortcutCycle 3 2 := ⟨by omega, by omega, S_cycle_three⟩

theorem reachesThree_iff_reachesLoop (n : ℕ) :
    ReachesThree n ↔ ∃ t : ℕ, InTrivialLoop (T^[t] n) := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, Or.inl ht⟩
  · rintro ⟨t, ht | ht | ht⟩
    · exact ⟨t, ht⟩
    · refine ⟨2 + t, ?_⟩
      rw [Function.iterate_add_apply, ht]
      decide
    · refine ⟨1 + t, ?_⟩
      rw [Function.iterate_add_apply, ht]
      decide

theorem T_iterate_inTrivialLoop {n : ℕ} (hn : InTrivialLoop n) (t : ℕ) :
    InTrivialLoop (T^[t] n) := by
  induction t with
  | zero => exact hn
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h3 | h12 | h6
    · rw [h3, T_three]; exact Or.inr (Or.inl rfl)
    · rw [h12, T_twelve]; exact Or.inr (Or.inr rfl)
    · rw [h6, T_six]; exact Or.inl rfl

end XorCollatz
