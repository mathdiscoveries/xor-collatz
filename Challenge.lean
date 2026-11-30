/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# Palomar Challenge: XOR Collatz (150 Compared Theorems)

Self-contained Lean 4.35 + Mathlib specification of the XOR Collatz map
`T(n) = n / 2` (even) and `T(n) = h(n) = (3n + 1) ⊕ 2n` (odd), covering all six
proved main results (Theorems 1, 2, 4, 5 and Propositions 3, 6): carry identity
and fair-parity bijection, the `11`-regime exact `+2 / -1` bit-length walk and
`2:1` cycle balance, Mersenne collapse, alternating-bit climb and hidden
`𝔽₂[x]` base-16 dynamics, convergence of the swapped-order companion `Ttilde`,
and pure-kernel `2`-adic short-cycle exclusion (`L ≤ 12` shortcut, `p ≤ 18`
plain), exhaustive convergence through `10,000`, worked examples, benchmarks,
and negative-mutation controls. Conjecture 7 (`XorCollatzConjecture` and
`NoNontrivialCyclesConjecture`) remains explicitly open.
-/

@[expose] public section

namespace XorCollatzChallenge

open Polynomial
open scoped BigOperators

/-! ### Core definitions -/

def h (n : ℕ) : ℕ :=
  (3 * n + 1) ^^^ (2 * n)

def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else h n

def S (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else h n / 2

def bitLen (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.log2 n + 1

def in11Regime (x : ℕ) : Prop :=
  3 ≤ x ∧ 3 * 2 ^ (bitLen x - 2) ≤ x ∧ x < 2 ^ bitLen x

def InTrivialLoop (n : ℕ) : Prop :=
  n = 3 ∨ n = 12 ∨ n = 6

def IsCycle (x p : ℕ) : Prop :=
  1 ≤ x ∧ 1 ≤ p ∧ T^[p] x = x

def IsShortcutCycle (x L : ℕ) : Prop :=
  1 ≤ x ∧ 1 ≤ L ∧ S^[L] x = x

def ReachesThree (n : ℕ) : Prop :=
  ∃ t : ℕ, T^[t] n = 3

def XorCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ReachesThree n

def NoNontrivialCyclesConjecture : Prop :=
  ∀ x p : ℕ, IsCycle x p → InTrivialLoop x

def bitDiff (b a : ℕ) : ℕ :=
  b &&& (a ^^^ b)

def v2Aux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m =>
    if m = 0 then 0
    else if m % 2 = 0 then v2Aux fuel (m / 2) + 1
    else 0

def v2 (m : ℕ) : ℕ :=
  v2Aux m m

def parityVec (k n : ℕ) : Fin k → Bool :=
  fun i => decide ((S^[i.val] n) % 2 = 1)

def parityVecZMod (k : ℕ) (z : ZMod (2 ^ k)) : Fin k → Bool :=
  parityVec k z.val

def oddSteps (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | N + 1 => oddSteps x N + if (T^[N] x) % 2 = 1 then 1 else 0

def evenSteps (x N : ℕ) : ℕ :=
  N - oddSteps x N

def shortcutOddSteps (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => shortcutOddSteps x L + if (S^[L] x) % 2 = 1 then 1 else 0

def shortcutEvenSteps (x L : ℕ) : ℕ :=
  L - shortcutOddSteps x L

def A (k : ℕ) : ℕ :=
  (4 ^ k - 1) / 3

def g (b : ℕ) : ℕ :=
  ((3 * b + 2) ^^^ (2 * b)) ^^^ 1

def eval16 (P : Polynomial (ZMod 2)) : ℕ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).val * 16 ^ i

def Phi (P : Polynomial (ZMod 2)) : ℕ :=
  6 * eval16 P

noncomputable def D : ℕ → Polynomial (ZMod 2)
  | 0 => 0
  | k + 1 => (X + 1) * D k + 1

def Ttilde (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (n ^^^ (2 * n)) + 1

def Stilde (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else ((n ^^^ (2 * n)) + 1) / 2

def InSwappedLoop1 (n : ℕ) : Prop :=
  n = 1 ∨ n = 4 ∨ n = 2

def InSwappedLoop3 (n : ℕ) : Prop :=
  n = 3 ∨ n = 6

def maj (x y z : Bool) : Bool :=
  (x && y) || (x && z) || (y && z)

def add3Carry (a : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => maj (a.testBit k) ((2 * a).testBit k) (add3Carry a k)

/-! ### 1. Bit-length toolkit, `T`/`S` positivity, and the `3`-cycle (22 theorems) -/

theorem bitLen_zero : bitLen 0 = 0 := by sorry

theorem bitLen_of_pos {n : ℕ} (hn : 1 ≤ n) : bitLen n = Nat.log2 n + 1 := by sorry

theorem bitLen_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ bitLen n := by sorry

theorem two_pow_pred_bitLen_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ (bitLen n - 1) ≤ n := by sorry

theorem lt_two_pow_bitLen {n : ℕ} (hn : 1 ≤ n) : n < 2 ^ bitLen n := by sorry

theorem bitLen_eq_iff {n L : ℕ} (hn : 1 ≤ n) :
    bitLen n = L ↔ 1 ≤ L ∧ 2 ^ (L - 1) ≤ n ∧ n < 2 ^ L := by sorry

theorem bitLen_le_iff {n L : ℕ} (hn : 1 ≤ n) : bitLen n ≤ L ↔ n < 2 ^ L := by sorry

theorem le_bitLen_iff {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) :
    L ≤ bitLen n ↔ 2 ^ (L - 1) ≤ n := by sorry

theorem bitLen_mono {a b : ℕ} (hab : a ≤ b) : bitLen a ≤ bitLen b := by sorry

theorem bitLen_div_two {n : ℕ} (hn : 2 ≤ n) : bitLen (n / 2) = bitLen n - 1 := by sorry

theorem bitLen_two_mul {n : ℕ} (hn : 1 ≤ n) : bitLen (2 * n) = bitLen n + 1 := by sorry

theorem bitLen_pow_two (k : ℕ) : bitLen (2 ^ k) = k + 1 := by sorry

theorem testBit_top_of_bitLen {n : ℕ} (hn : 1 ≤ n) :
    n.testBit (bitLen n - 1) = true := by sorry

theorem testBit_eq_false_of_ge_bitLen {n k : ℕ} (hk : bitLen n ≤ k) :
    n.testBit k = false := by sorry

theorem h_even_of_odd {n : ℕ} (hn : n % 2 = 1) : h n % 2 = 0 := by sorry

theorem S_eq_T_two_of_odd {n : ℕ} (hn : n % 2 = 1) : S n = T (T n) := by sorry

theorem h_pos_of_odd {n : ℕ} (hn : n % 2 = 1) : 1 ≤ h n := by sorry

theorem T_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ T n := by sorry

theorem T_iterate_pos {n : ℕ} (hn : 1 ≤ n) (t : ℕ) : 1 ≤ T^[t] n := by sorry

theorem S_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ S n := by sorry

theorem T_cycle_three : T^[3] 3 = 3 := by sorry

theorem reachesThree_iff_reachesLoop (n : ℕ) :
    ReachesThree n ↔ ∃ t : ℕ, InTrivialLoop (T^[t] n) := by sorry

/-! ### 2. Theorem 1: Carry identity, strict bounds, and fair-parity bijection (26 theorems) -/

theorem testBit_bitDiff (b a i : ℕ) :
    (bitDiff b a).testBit i = (b.testBit i && !(a.testBit i)) := by sorry

theorem add_eq_xor_add_two_mul_and (x y : ℕ) :
    x + y = (x ^^^ y) + 2 * (x &&& y) := by sorry

theorem xor_eq_sub_add_two_mul_bitDiff {a b : ℕ} (hba : b ≤ a) :
    a ^^^ b = (a - b) + 2 * bitDiff b a := by sorry

theorem bitDiff_eq_sub_and (b a : ℕ) : bitDiff b a = b - (a &&& b) := by sorry

theorem bitDiff_le_left (b a : ℕ) : bitDiff b a ≤ b := by sorry

theorem h_carry_identity (n : ℕ) :
    h n = (n + 1) + 2 * bitDiff (2 * n) (3 * n + 1) := by sorry

theorem h_carry_identity_sub_and (n : ℕ) :
    h n = (n + 1) + 2 * (2 * n - ((3 * n + 1) &&& (2 * n))) := by sorry

theorem h_upper_bound (n : ℕ) : h n ≤ 5 * n + 1 := by sorry

theorem v2_zero : v2 0 = 0 := by sorry

theorem v2_of_odd {m : ℕ} (hm : m % 2 = 1) : v2 m = 0 := by sorry

theorem v2_of_even {m : ℕ} (hm : 1 ≤ m) (he : m % 2 = 0) : v2 m = v2 (m / 2) + 1 := by sorry

theorem exists_odd_mul_two_pow_v2 {m : ℕ} (hm : 1 ≤ m) :
    ∃ q : ℕ, m = 2 ^ v2 m * (2 * q + 1) := by sorry

theorem v2_succ_pos_of_odd {n : ℕ} (hn : n % 2 = 1) : 1 ≤ v2 (n + 1) := by sorry

theorem testBit_bitDiff_v2_of_odd {n : ℕ} (hn : n % 2 = 1) :
    (bitDiff (2 * n) (3 * n + 1)).testBit (v2 (n + 1)) = true := by sorry

theorem h_lower_bound_v2 {n : ℕ} (hn : n % 2 = 1) :
    (n + 1) + 2 ^ (v2 (n + 1) + 1) ≤ h n := by sorry

theorem h_lower_bound {n : ℕ} (hn : n % 2 = 1) : n + 5 ≤ h n := by sorry

theorem h_bounds {n : ℕ} (hn : n % 2 = 1) : n + 5 ≤ h n ∧ h n ≤ 5 * n + 1 := by sorry

theorem S_mod_congr {k n m : ℕ} (hk : 2 ≤ k) (hnm : n % 2 ^ k = m % 2 ^ k) :
    S n % 2 ^ (k - 1) = S m % 2 ^ (k - 1) := by sorry

theorem S_iterate_mod_congr {k r n m : ℕ} (hr : r < k) (hnm : n % 2 ^ k = m % 2 ^ k) :
    S^[r] n % 2 ^ (k - r) = S^[r] m % 2 ^ (k - r) := by sorry

theorem parityVec_mod_eq {k n m : ℕ} (hnm : n % 2 ^ k = m % 2 ^ k) :
    parityVec k n = parityVec k m := by sorry

theorem S_add_pow_two_mod {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    S (n + 2 ^ (k - 1)) % 2 ^ (k - 1) = (S n + 2 ^ (k - 2)) % 2 ^ (k - 1) := by sorry

theorem parityVec_inj_mod : ∀ (k : ℕ), 1 ≤ k →
    ∀ {n m : ℕ}, n < 2 ^ k → m < 2 ^ k → parityVec k n = parityVec k m → n = m := by sorry

theorem parityVec_bijective_fin {k : ℕ} (hk : 1 ≤ k) :
    Function.Bijective (fun r : Fin (2 ^ k) => parityVec k r.val) := by sorry

theorem parityVecZMod_natCast (k n : ℕ) :
    parityVecZMod k (n : ZMod (2 ^ k)) = parityVec k n := by sorry

theorem parityVec_bijective_zmod {k : ℕ} (hk : 1 ≤ k) :
    Function.Bijective (parityVecZMod k) := by sorry

theorem theorem1_parity_and_carry :
    (∀ n : ℕ, n % 2 = 1 →
      h n % 2 = 0 ∧
      h n = (n + 1) + 2 * bitDiff (2 * n) (3 * n + 1) ∧
      n + 5 ≤ h n ∧ h n ≤ 5 * n + 1) ∧
    (∀ k : ℕ, 1 ≤ k →
      (∀ n m : ℕ, n % 2 ^ k = m % 2 ^ k → parityVec k n = parityVec k m) ∧
      Function.Bijective (parityVecZMod k)) := by sorry

/-! ### 3. Theorem 2: The `11`-regime, exact bit-length walk, and cycle balance (24 theorems) -/

theorem in11Regime_bitLen_ge_two {x : ℕ} (hx : in11Regime x) : 2 ≤ bitLen x := by sorry

theorem in11Regime_iff_top_bits (x : ℕ) :
    in11Regime x ↔ 3 ≤ x ∧ x.testBit (bitLen x - 1) = true ∧ x.testBit (bitLen x - 2) = true := by sorry

theorem in11Regime_and_bitLen_T_even {x : ℕ} (hx : in11Regime x) (he : x % 2 = 0) :
    in11Regime (T x) ∧ bitLen (T x) = bitLen x - 1 := by sorry

theorem in11Regime_and_bitLen_T_odd {x : ℕ} (hx : in11Regime x) (ho : x % 2 = 1) :
    in11Regime (T x) ∧ bitLen (T x) = bitLen x + 2 := by sorry

theorem in11Regime_T {x : ℕ} (hx : in11Regime x) : in11Regime (T x) := by sorry

theorem in11Regime_T_iterate {x : ℕ} (hx : in11Regime x) (t : ℕ) :
    in11Regime (T^[t] x) := by sorry

theorem in11Regime_S {x : ℕ} (hx : in11Regime x) : in11Regime (S x) := by sorry

theorem bitLen_S_odd_of_in11 {x : ℕ} (hx : in11Regime x) (ho : x % 2 = 1) :
    bitLen (S x) = bitLen x + 1 := by sorry

theorem bitLen_S_even_of_in11 {x : ℕ} (hx : in11Regime x) (he : x % 2 = 0) :
    bitLen (S x) = bitLen x - 1 := by sorry

theorem in11Regime_S_iterate {x : ℕ} (hx : in11Regime x) (t : ℕ) :
    in11Regime (S^[t] x) := by sorry

theorem outside_11Regime_progress {n : ℕ} (hn : 2 ≤ n) (hout : ¬ in11Regime n) :
    in11Regime (T n) ∨ bitLen (T n) ≤ bitLen n - 1 ∨ bitLen (T (T n)) ≤ bitLen n - 1 := by sorry

theorem universal_entry_11Regime {n : ℕ} (hn : 1 ≤ n) :
    ∃ t : ℕ, t ≤ 2 * bitLen n - 1 ∧ in11Regime (T^[t] n) := by sorry

theorem oddSteps_add_evenSteps (x N : ℕ) : oddSteps x N + evenSteps x N = N := by sorry

theorem bitLen_walk_in11 {x : ℕ} (hx : in11Regime x) (N : ℕ) :
    (bitLen (T^[N] x) : ℤ) - (bitLen x : ℤ) =
      2 * (oddSteps x N : ℤ) - (evenSteps x N : ℤ) := by sorry

theorem bitLen_walk_drift_rat {x : ℕ} (hx : in11Regime x) {N : ℕ} (hN : 1 ≤ N) :
    (bitLen (T^[N] x) : ℚ) - (bitLen x : ℚ) =
      (3 * ((oddSteps x N : ℚ) / (N : ℚ)) - 1) * (N : ℚ) := by sorry

theorem fair_coin_drift_zero : (3 : ℚ) * (1 / 3 : ℚ) - 1 = 0 := by sorry

theorem cycle_in_11Regime {x p : ℕ} (hc : IsCycle x p) : in11Regime x := by sorry

theorem cycle_even_eq_two_odd {x p : ℕ} (hc : IsCycle x p) :
    evenSteps x p = 2 * oddSteps x p := by sorry

theorem cycle_period_eq_three_odd {x p : ℕ} (hc : IsCycle x p) :
    p = 3 * oddSteps x p ∧ 1 ≤ oddSteps x p := by sorry

theorem S_iterate_eq_T_iterate (x L : ℕ) :
    S^[L] x = T^[L + shortcutOddSteps x L] x := by sorry

theorem bitLen_S_walk_in11 {x : ℕ} (hx : in11Regime x) (L : ℕ) :
    (bitLen (S^[L] x) : ℤ) - (bitLen x : ℤ) =
      (shortcutOddSteps x L : ℤ) - (shortcutEvenSteps x L : ℤ) := by sorry

theorem shortcutCycle_balanced {x L : ℕ} (hc : IsShortcutCycle x L) :
    in11Regime x ∧ L = 2 * shortcutOddSteps x L ∧ shortcutEvenSteps x L = shortcutOddSteps x L := by sorry

theorem exists_shortcutCycle_of_cycle {x p : ℕ} (hc : IsCycle x p) :
    ∃ r < p, ∃ L : ℕ, IsShortcutCycle (T^[r] x) L ∧ 3 * L = 2 * p := by sorry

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
      in11Regime x ∧ evenSteps x p = 2 * oddSteps x p ∧ p = 3 * oddSteps x p) := by sorry

/-! ### 4. Proposition 3: Mersenne collapse (6 theorems) -/

theorem h_mersenne {m : ℕ} (hm : 1 ≤ m) : h (2 ^ m - 1) = 3 * 2 ^ m := by sorry

theorem T_mersenne {m : ℕ} (hm : 1 ≤ m) : T (2 ^ m - 1) = 3 * 2 ^ m := by sorry

theorem T_iterate_three_mul_pow_two (m : ℕ) :
    ∀ k : ℕ, k ≤ m → T^[k] (3 * 2 ^ m) = 3 * 2 ^ (m - k) := by sorry

theorem mersenne_reaches_three {m : ℕ} (hm : 1 ≤ m) : T^[m + 1] (2 ^ m - 1) = 3 := by sorry

theorem mersenne_orbit_before_three {m t : ℕ} (hm : 1 ≤ m) (ht1 : 1 ≤ t) (htm : t ≤ m) :
    T^[t] (2 ^ m - 1) = 3 * 2 ^ (m + 1 - t) ∧ 3 < T^[t] (2 ^ m - 1) := by sorry

theorem proposition3_mersenne_collapse {m : ℕ} (hm : 1 ≤ m) :
    h (2 ^ m - 1) = 3 * 2 ^ m ∧
    T^[m + 1] (2 ^ m - 1) = 3 ∧
    (∀ t : ℕ, 1 ≤ t → t ≤ m → T^[t] (2 ^ m - 1) ≠ 3) := by sorry

/-! ### 5. Theorem 4: Alternating starts and base-16 `𝔽₂[x]` dynamics (28 theorems) -/

theorem three_dvd_four_pow_sub_one (k : ℕ) : 3 ∣ 4 ^ k - 1 := by sorry

theorem three_mul_A_add_one (k : ℕ) : 3 * A k + 1 = 4 ^ k := by sorry

theorem A_succ (r : ℕ) : A (r + 1) = 4 ^ r + A r := by sorry

theorem A_odd {r : ℕ} (hr : 1 ≤ r) : A r % 2 = 1 := by sorry

theorem two_mul_A_lt_four_pow (r : ℕ) : 2 * A r < 4 ^ r := by sorry

theorem A_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ A k := by sorry

theorem bitLen_A {k : ℕ} (hk : 1 ≤ k) : bitLen (A k) = 2 * k - 1 := by sorry

theorem tail_strip (a : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    let x := a * 4 ^ r + A r
    x % 2 = 1 ∧ (S x) % 2 = 1 ∧
    h x = h a * 4 ^ r + 2 * A r ∧
    T^[2] x = S x ∧
    T^[3] x = 2 * (g (h a) * 4 ^ (r - 1) + A (r - 1)) ∧
    T^[4] x = g (h a) * 4 ^ (r - 1) + A (r - 1) ∧
    S^[2] x = g (h a) * 4 ^ (r - 1) + A (r - 1) := by sorry

theorem eval16_zero : eval16 0 = 0 := by sorry

theorem eval16_one : eval16 1 = 1 := by sorry

theorem eval16_C_add_X_mul (c : ZMod 2) (Q : Polynomial (ZMod 2)) :
    eval16 (C c + X * Q) = c.val + 16 * eval16 Q := by sorry

theorem eval16_X_pow (m : ℕ) : eval16 (X ^ m) = 16 ^ m := by sorry

theorem g_h_Phi (P : Polynomial (ZMod 2)) :
    g (h (Phi P)) = Phi ((X + 1) * P + 1) := by sorry

theorem X_mul_D (k : ℕ) : X * D k = (X + 1) ^ k + 1 := by sorry

theorem alternating_invariant (k : ℕ) : ∀ m ≤ k,
    T^[4 * m] (A k) = Phi (D m) * 4 ^ (k - m) + A (k - m) ∧
    S^[2 * m] (A k) = Phi (D m) * 4 ^ (k - m) + A (k - m) := by sorry

theorem alternating_at_4k (k : ℕ) :
    T^[4 * k] (A k) = Phi (D k) ∧ S^[2 * k] (A k) = Phi (D k) ∧
    Phi (D k) = 6 * eval16 (D k) := by sorry

theorem alternating_at_4k_sub_one {k : ℕ} (hk : 1 ≤ k) :
    T^[4 * k - 1] (A k) = 2 * Phi (D k) := by sorry

theorem X_add_one_pow_two_pow (j : ℕ) :
    ((X : Polynomial (ZMod 2)) + 1) ^ (2 ^ j) = X ^ (2 ^ j) + 1 := by sorry

theorem D_two_pow {j : ℕ} (hj : 1 ≤ j) : D (2 ^ j) = X ^ (2 ^ j - 1) := by sorry

theorem Phi_D_two_pow {j : ℕ} (hj : 1 ≤ j) :
    Phi (D (2 ^ j)) = 3 * 2 ^ (4 * 2 ^ j - 3) := by sorry

theorem alternating_two_pow_peak_and_three {j : ℕ} (hj : 1 ≤ j) :
    let k := 2 ^ j
    T^[4 * k - 1] (A k) = 3 * 2 ^ (4 * k - 2) ∧
    T^[4 * k] (A k) = 3 * 2 ^ (4 * k - 3) ∧
    T^[8 * k - 3] (A k) = 3 := by sorry

theorem alternating_step1_in11 {k : ℕ} (hk : 1 ≤ k) :
    in11Regime (T (A k)) ∧ bitLen (T (A k)) = 2 * k + 1 := by sorry

theorem alternating_bitLen_climb {k : ℕ} (hk : 1 ≤ k) :
    ∀ s < 2 * k,
      (T^[2 * s] (A k)) % 2 = 1 ∧ (T^[2 * s + 1] (A k)) % 2 = 0 ∧
      bitLen (T^[2 * s + 1] (A k)) = 2 * k + 1 + s ∧
      bitLen (T^[2 * s + 2] (A k)) = 2 * k + s := by sorry

theorem alternating_two_pow_strict_peak_and_first_hit {j : ℕ} (hj : 1 ≤ j) :
    let k := 2 ^ j
    (∀ t : ℕ, t ≠ 4 * k - 1 → T^[t] (A k) < 3 * 2 ^ (4 * k - 2)) ∧
    (∀ t : ℕ, t < 8 * k - 3 → T^[t] (A k) ≠ 3) := by sorry

theorem alternating_peak_ratio_eq {k : ℕ} (hk : 1 ≤ k) :
    (3 * (2 : ℝ) ^ (4 * k - 2)) / ((A k : ℝ) ^ 2) =
      (27 / 4 : ℝ) / (1 - (1 / 2 : ℝ) ^ (2 * k)) ^ 2 := by sorry

theorem alternating_peak_ratio_tendsto :
    Filter.Tendsto
      (fun j : ℕ => (3 * (2 : ℝ) ^ (4 * 2 ^ j - 2)) / ((A (2 ^ j) : ℝ) ^ 2))
      Filter.atTop (nhds (27 / 4 : ℝ)) := by sorry

theorem alternating_j0_exception :
    A 1 = 1 ∧ T 1 = 6 ∧ T^[2] 1 = 3 ∧
    (∀ t ≤ 2, T^[t] 1 ≤ 6) ∧ (2 ≠ 8 * 1 - 3) ∧ (6 ≠ 3 * 2 ^ (4 * 1 - 2)) := by sorry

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
    (A 1 = 1 ∧ T 1 = 6 ∧ T^[2] 1 = 3) := by sorry

/-! ### 6. Theorem 5: Swapped-order companion `Ttilde` (17 theorems) -/

theorem Ttilde_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Ttilde n := by sorry

theorem Ttilde_iterate_pos {n : ℕ} (hn : 1 ≤ n) (t : ℕ) : 1 ≤ Ttilde^[t] n := by sorry

theorem Ttilde_even_of_odd {n : ℕ} (ho : n % 2 = 1) : (Ttilde n) % 2 = 0 := by sorry

theorem Ttilde_two_of_odd {n : ℕ} (ho : n % 2 = 1) : Ttilde (Ttilde n) = Stilde n := by sorry

theorem Ttilde_iterate_loop1 {x : ℕ} (hx : InSwappedLoop1 x) (t : ℕ) :
    InSwappedLoop1 (Ttilde^[t] x) := by sorry

theorem Ttilde_iterate_loop3 {x : ℕ} (hx : InSwappedLoop3 x) (t : ℕ) :
    InSwappedLoop3 (Ttilde^[t] x) := by sorry

theorem Ttilde_iterate_pow_two (m : ℕ) : ∀ k ≤ m, Ttilde^[k] (2 ^ m) = 2 ^ (m - k) := by sorry

theorem Ttilde_odd_bounds {n : ℕ} (hn : 1 ≤ n) (ho : n % 2 = 1) :
    2 ^ bitLen n ≤ n ^^^ (2 * n) ∧ n ^^^ (2 * n) < 2 ^ (bitLen n + 1) ∧
    2 ^ bitLen n + 1 ≤ Ttilde n ∧ Ttilde n ≤ 2 ^ (bitLen n + 1) := by sorry

theorem Ttilde_odd_dichotomy {n : ℕ} (hn : 1 ≤ n) (ho : n % 2 = 1) :
    Ttilde n = 2 ^ (bitLen n + 1) ∨ bitLen (Ttilde (Ttilde n)) ≤ bitLen n := by sorry

theorem swapped_odd_bitLen_bound : ∀ (t n : ℕ), 1 ≤ n →
    ((Ttilde^[t] n) % 2 = 1 → bitLen (Ttilde^[t] n) ≤ bitLen n) ∧
    (n % 2 = 0 → (Ttilde^[t] n) % 2 = 1 → bitLen (Ttilde^[t] n) < bitLen n) := by sorry

theorem swapped_odd_bitLen_nonincreasing {n t₁ t₂ : ℕ} (hn : 1 ≤ n) (hle : t₁ ≤ t₂)
    (ho₂ : (Ttilde^[t₂] n) % 2 = 1) :
    bitLen (Ttilde^[t₂] n) ≤ bitLen (Ttilde^[t₁] n) := by sorry

theorem mod_four_eq_three_of_Stilde_odd {n : ℕ} (ho : n % 2 = 1) (hso : Stilde n % 2 = 1) :
    n % 4 = 3 := by sorry

theorem Stilde_testBit_of_mod_four {n : ℕ} (h4 : n % 4 = 3) (r : ℕ) (hr : 1 ≤ r) :
    (Stilde n).testBit r = xor (n.testBit r) (n.testBit (r + 1)) := by sorry

theorem swapped_strict_bitLen_drop {n : ℕ} (hn : 1 ≤ n) (ho : n % 2 = 1) (hL : 3 ≤ bitLen n) :
    ∃ t : ℕ, bitLen (Ttilde^[t] n) < bitLen n := by sorry

theorem swapped_reaches_one_or_three : ∀ n : ℕ, 1 ≤ n →
    ∃ t : ℕ, Ttilde^[t] n = 1 ∨ Ttilde^[t] n = 3 := by sorry

theorem swapped_cycle_classification {x p : ℕ} (hx : 1 ≤ x) (hp : 1 ≤ p)
    (hcyc : Ttilde^[p] x = x) : InSwappedLoop1 x ∨ InSwappedLoop3 x := by sorry

theorem theorem5_swapped :
    (∀ n t₁ t₂ : ℕ, 1 ≤ n → t₁ ≤ t₂ → (Ttilde^[t₂] n) % 2 = 1 →
      bitLen (Ttilde^[t₂] n) ≤ bitLen (Ttilde^[t₁] n)) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, InSwappedLoop1 (Ttilde^[t] n) ∨ InSwappedLoop3 (Ttilde^[t] n)) ∧
    (∀ x p : ℕ, 1 ≤ x → 1 ≤ p → Ttilde^[p] x = x → InSwappedLoop1 x ∨ InSwappedLoop3 x) := by sorry

/-! ### 7. Proposition 6: `2`-adic column equations, short-cycle exclusion, sweep, examples (21 theorems) -/

theorem testBit_three_mul_add_one (a k : ℕ) :
    (3 * a + 1).testBit k = xor (xor (a.testBit k) ((2 * a).testBit k)) (add3Carry a k) := by sorry

theorem testBit_h (a k : ℕ) : (h a).testBit k = xor (a.testBit k) (add3Carry a k) := by sorry

theorem add3Carry_one (a : ℕ) : add3Carry a 1 = a.testBit 0 := by sorry

theorem add3Carry_succ_succ (a k : ℕ) :
    add3Carry a (k + 2) = maj (a.testBit (k + 1)) (a.testBit k) (add3Carry a (k + 1)) := by sorry

theorem testBit_succ_eq_xor_S (a k : ℕ) :
    a.testBit (k + 1) = xor ((S a).testBit k) (a.testBit 0 && add3Carry a (k + 1)) := by sorry

theorem add3Carry_eq_false_of_lt {a k : ℕ} (hlt : 3 * a + 1 < 2 ^ k) :
    add3Carry a k = false := by sorry

theorem no_nontrivial_shortcut_cycle_le_12 {x L : ℕ} (hcyc : IsShortcutCycle x L) (hL : L ≤ 12) :
    x = 3 ∨ x = 6 := by sorry

theorem no_nontrivial_cycle_le_18 {x p : ℕ} (hc : IsCycle x p) (hp : p ≤ 18) :
    InTrivialLoop x := by sorry

theorem example_25 : 3 * 25 + 1 = 76 ∧ 2 * 25 = 50 ∧ h 25 = 126 ∧ T 25 = 126 := by sorry

theorem table1_odd_steps : h 5 = 26 ∧ h 13 = 50 ∧ h 25 = 126 ∧ h 63 = 192 := by sorry

theorem orbit5_values :
    T^[0] 5 = 5 ∧ T^[1] 5 = 26 ∧ T^[2] 5 = 13 ∧ T^[3] 5 = 50 ∧
    T^[4] 5 = 25 ∧ T^[5] 5 = 126 ∧ T^[6] 5 = 63 ∧ T^[7] 5 = 192 ∧
    T^[8] 5 = 96 ∧ T^[9] 5 = 48 ∧ T^[10] 5 = 24 ∧ T^[11] 5 = 12 ∧
    T^[12] 5 = 6 ∧ T^[13] 5 = 3 := by sorry

theorem orbit5_summary :
    T^[11] 5 = 12 ∧ (∀ t : ℕ, t < 11 → ¬ InTrivialLoop (T^[t] 5)) ∧
    T^[13] 5 = 3 ∧ (∀ t : ℕ, t < 13 → T^[t] 5 ≠ 3) ∧
    oddSteps 5 13 = 4 ∧ evenSteps 5 13 = 9 ∧
    T^[7] 5 = 192 ∧ (∀ t : ℕ, T^[t] 5 ≤ 192) := by sorry

theorem section1_python_box :
    T 3 = 12 ∧ T 12 = 6 ∧ T 6 = 3 ∧ T 25 = 126 ∧ T^[13] 5 = 3 ∧ T^[17] (2 ^ 16 - 1) = 3 := by sorry

theorem benchmark_179477 :
    T^[40] 179477 = 4231065648 ∧ T^[143] 179477 = 12 ∧
    T^[145] 179477 = 3 ∧ oddSteps 179477 143 = 43 := by sorry

theorem benchmark_87381 :
    A 9 = 87381 ∧ T^[74] 87381 = 68719476732 ∧
    T^[109] 87381 = 12 ∧ T^[111] 87381 = 3 := by sorry

theorem benchmark_764837 :
    T^[38] 764837 = 67712054028 ∧ T^[157] 764837 = 12 ∧
    T^[159] 764837 = 3 ∧ oddSteps 764837 157 = 47 := by sorry

theorem mutation1_no_carries_trivial :
    (∀ n : ℕ, ((2 * n) ^^^ (n + 1)) ^^^ (2 * n) = n + 1) ∧
    (((2 * 3) ^^^ (3 + 1)) ^^^ (2 * 3) ≠ 12) ∧
    (((2 * 25) ^^^ (25 + 1)) ^^^ (2 * 25) ≠ 126) := by sorry

theorem mutation2_alternating_k1_exception :
    A 1 = 1 ∧ T^[2] 1 = 3 ∧ (2 ≠ 8 * 1 - 3) ∧ (T 1 = 6) ∧ (6 ≠ 3 * 2 ^ (4 * 1 - 2)) := by sorry

theorem mutation3_outside_11Regime_fails_walk :
    ¬ in11Regime 9 ∧ h 9 = 14 ∧ bitLen 9 = 4 ∧ bitLen (h 9) = 4 ∧
    bitLen (h 9) ≠ bitLen 9 + 2 := by sorry

theorem mutation4_swapped_two_disjoint_loops :
    Ttilde^[3] 1 = 1 ∧ Ttilde^[2] 3 = 3 ∧ ∀ t : ℕ, Ttilde^[t] 1 ≠ 3 := by sorry

theorem all_reach_three_le_10000 : ∀ n : ℕ, 1 ≤ n → n ≤ 10000 → ReachesThree n := by sorry

/-! ### 8. Version 2 headline alignment bundles (6 theorems) -/

theorem paper_thm1_parity_and_carry :
    (∀ b a i : ℕ, (bitDiff b a).testBit i = (b.testBit i && !(a.testBit i))) ∧
    (∀ n : ℕ, n % 2 = 1 →
      h n % 2 = 0 ∧
      h n = (n + 1) + 2 * bitDiff (2 * n) (3 * n + 1) ∧
      h n = (n + 1) + 2 * (2 * n - ((3 * n + 1) &&& (2 * n))) ∧
      (n + 1) + 2 ^ (v2 (n + 1) + 1) ≤ h n ∧
      n + 5 ≤ h n ∧ h n ≤ 5 * n + 1) ∧
    (∀ k : ℕ, 1 ≤ k →
      (∀ n m : ℕ, n % 2 ^ k = m % 2 ^ k → parityVec k n = parityVec k m) ∧
      (∀ n : ℕ, parityVecZMod k (n : ZMod (2 ^ k)) = parityVec k n) ∧
      Function.Bijective (parityVecZMod k)) := by sorry

theorem paper_thm2_walk_11_regime :
    (∀ x : ℕ, in11Regime x ↔
      3 ≤ x ∧ x.testBit (bitLen x - 1) = true ∧ x.testBit (bitLen x - 2) = true) ∧
    (∀ x : ℕ, in11Regime x →
      in11Regime (T x) ∧
      (x % 2 = 1 → bitLen (T x) = bitLen x + 2) ∧
      (x % 2 = 0 → bitLen (T x) = bitLen x - 1)) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ t ≤ 2 * bitLen n - 1, in11Regime (T^[t] n)) ∧
    (∀ x N : ℕ, in11Regime x →
      (bitLen (T^[N] x) : ℤ) - (bitLen x : ℤ) =
        2 * (oddSteps x N : ℤ) - (evenSteps x N : ℤ)) ∧
    (∀ x N : ℕ, in11Regime x → 1 ≤ N →
      (bitLen (T^[N] x) : ℚ) - (bitLen x : ℚ) =
        (3 * ((oddSteps x N : ℚ) / (N : ℚ)) - 1) * (N : ℚ)) ∧
    ((3 : ℚ) * (1 / 3 : ℚ) - 1 = 0) ∧
    (∀ x p : ℕ, IsCycle x p →
      in11Regime x ∧
      evenSteps x p = 2 * oddSteps x p ∧
      p = 3 * oddSteps x p ∧
      1 ≤ oddSteps x p ∧
      ∃ r < p, IsShortcutCycle (T^[r] x) (2 * oddSteps x p)) ∧
    (∀ x L : ℕ, IsShortcutCycle x L →
      in11Regime x ∧ L = 2 * shortcutOddSteps x L ∧
      shortcutEvenSteps x L = shortcutOddSteps x L) := by sorry

theorem paper_prop3_mersenne_collapse :
    ∀ m : ℕ, 1 ≤ m →
      h (2 ^ m - 1) = 3 * 2 ^ m ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ m →
        T^[t] (2 ^ m - 1) = 3 * 2 ^ (m + 1 - t) ∧ 3 < T^[t] (2 ^ m - 1)) ∧
      T^[m + 1] (2 ^ m - 1) = 3 := by sorry

theorem paper_thm4_alternating :
    (∀ k : ℕ, 1 ≤ k → bitLen (A k) = 2 * k - 1 ∧ 3 * A k + 1 = 4 ^ k) ∧
    (∀ k : ℕ, X * D k = (X + 1) ^ k + 1) ∧
    (∀ P : Polynomial (ZMod 2), g (h (Phi P)) = Phi ((X + 1) * P + 1)) ∧
    (∀ k : ℕ, 1 ≤ k →
      (∀ s < 2 * k, (T^[2 * s] (A k)) % 2 = 1 ∧ (T^[2 * s + 1] (A k)) % 2 = 0) ∧
      T^[4 * k] (A k) = Phi (D k) ∧
      S^[2 * k] (A k) = Phi (D k) ∧
      Phi (D k) = 6 * eval16 (D k)) ∧
    (∀ j : ℕ, 1 ≤ j →
      let k := 2 ^ j
      T^[4 * k - 1] (A k) = 3 * 2 ^ (4 * k - 2) ∧
      T^[8 * k - 3] (A k) = 3 ∧
      (∀ t : ℕ, t ≠ 4 * k - 1 → T^[t] (A k) < 3 * 2 ^ (4 * k - 2)) ∧
      (∀ t : ℕ, t < 8 * k - 3 → T^[t] (A k) ≠ 3) ∧
      (3 * (2 : ℝ) ^ (4 * k - 2)) / ((A k : ℝ) ^ 2) =
        (27 / 4 : ℝ) / (1 - (1 / 2 : ℝ) ^ (2 * k)) ^ 2) ∧
    Filter.Tendsto
      (fun j : ℕ => (3 * (2 : ℝ) ^ (4 * 2 ^ j - 2)) / ((A (2 ^ j) : ℝ) ^ 2))
      Filter.atTop (nhds (27 / 4 : ℝ)) ∧
    (A 1 = 1 ∧ T 1 = 6 ∧ T^[2] 1 = 3 ∧
      (∀ t ≤ 2, T^[t] 1 ≤ 6) ∧ (2 ≠ 8 * 1 - 3) ∧ (6 ≠ 3 * 2 ^ (4 * 1 - 2))) := by sorry

theorem paper_thm5_swapped :
    (∀ n t₁ t₂ : ℕ, 1 ≤ n → t₁ ≤ t₂ → (Ttilde^[t₂] n) % 2 = 1 →
      bitLen (Ttilde^[t₂] n) ≤ bitLen (Ttilde^[t₁] n)) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, InSwappedLoop1 (Ttilde^[t] n) ∨ InSwappedLoop3 (Ttilde^[t] n)) ∧
    (∀ x p : ℕ, 1 ≤ x → 1 ≤ p → Ttilde^[p] x = x → InSwappedLoop1 x ∨ InSwappedLoop3 x) ∧
    (Ttilde 1 = 4 ∧ Ttilde 4 = 2 ∧ Ttilde 2 = 1 ∧ Ttilde 3 = 6 ∧ Ttilde 6 = 3) := by sorry

theorem paper_prop6_kernel_verification :
    (∀ x L : ℕ, IsShortcutCycle x L → L ≤ 12 → x = 3 ∨ x = 6) ∧
    (∀ x p : ℕ, IsCycle x p → p ≤ 18 → InTrivialLoop x) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 10000 → ReachesThree n) ∧
    (T 3 = 12 ∧ T 12 = 6 ∧ T 6 = 3 ∧ IsCycle 3 3 ∧ IsShortcutCycle 3 2) ∧
    (3 * 25 + 1 = 76 ∧ 2 * 25 = 50 ∧ h 25 = 126 ∧ T 25 = 126) ∧
    (h 5 = 26 ∧ h 13 = 50 ∧ h 25 = 126 ∧ h 63 = 192) ∧
    (T^[0] 5 = 5 ∧ T^[1] 5 = 26 ∧ T^[2] 5 = 13 ∧ T^[3] 5 = 50 ∧
     T^[4] 5 = 25 ∧ T^[5] 5 = 126 ∧ T^[6] 5 = 63 ∧ T^[7] 5 = 192 ∧
     T^[8] 5 = 96 ∧ T^[9] 5 = 48 ∧ T^[10] 5 = 24 ∧ T^[11] 5 = 12 ∧
     T^[12] 5 = 6 ∧ T^[13] 5 = 3) ∧
    (T^[11] 5 = 12 ∧ (∀ t : ℕ, t < 11 → ¬ InTrivialLoop (T^[t] 5)) ∧
     T^[13] 5 = 3 ∧ (∀ t : ℕ, t < 13 → T^[t] 5 ≠ 3) ∧
     oddSteps 5 13 = 4 ∧ evenSteps 5 13 = 9 ∧
     T^[7] 5 = 192 ∧ (∀ t : ℕ, T^[t] 5 ≤ 192)) ∧
    (T^[17] (2 ^ 16 - 1) = 3) ∧
    (T^[40] 179477 = 4231065648 ∧ T^[143] 179477 = 12 ∧
     T^[145] 179477 = 3 ∧ oddSteps 179477 143 = 43) ∧
    (A 9 = 87381 ∧ T^[74] 87381 = 68719476732 ∧
     T^[109] 87381 = 12 ∧ T^[111] 87381 = 3) ∧
    (T^[38] 764837 = 67712054028 ∧ T^[157] 764837 = 12 ∧
     T^[159] 764837 = 3 ∧ oddSteps 764837 157 = 47) ∧
    ((∀ n : ℕ, ((2 * n) ^^^ (n + 1)) ^^^ (2 * n) = n + 1) ∧
     (((2 * 3) ^^^ (3 + 1)) ^^^ (2 * 3) ≠ 12) ∧
     (((2 * 25) ^^^ (25 + 1)) ^^^ (2 * 25) ≠ 126)) ∧
    (A 1 = 1 ∧ T^[2] 1 = 3 ∧ (2 ≠ 8 * 1 - 3) ∧ (T 1 = 6) ∧ (6 ≠ 3 * 2 ^ (4 * 1 - 2))) ∧
    (¬ in11Regime 9 ∧ h 9 = 14 ∧ bitLen 9 = 4 ∧ bitLen (h 9) = 4 ∧
     bitLen (h 9) ≠ bitLen 9 + 2) ∧
    (Ttilde^[3] 1 = 1 ∧ Ttilde^[2] 3 = 3 ∧ ∀ t : ℕ, Ttilde^[t] 1 ≠ 3) := by sorry

end XorCollatzChallenge
