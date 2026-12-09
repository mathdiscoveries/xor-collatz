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
# Palomar Challenge: XOR Collatz (6 Headline Theorems)

Self-contained Lean 4.35 + Mathlib specification of the XOR Collatz map
`T(n) = n / 2` (even `n`), `T(n) = h(n) = (3n + 1) ⊕ 2n` (odd `n`), comparing all
6 proved structural headline results:
1. `paper_thm1_parity_and_carry` — carry identity, sharp bounds, and fair-parity bijection;
2. `paper_thm2_walk_11_regime` — `11`-regime closure, `+2 / -1` walk, algebraic drift neutral point, and cycle balance;
3. `paper_prop3_mersenne_collapse` — exact Mersenne collapse `2^m - 1 → 3` in `m + 1` steps;
4. `paper_thm4_alternating` — alternating-bit climb, base-16 `𝔽₂[x]` dynamics, and `27/4` peak limit along `k = 2^j`;
5. `paper_thm5_swapped` — complete convergence of the swapped-order companion `Ttilde`;
6. `paper_prop6_kernel_verification` — pure-kernel short-cycle exclusion (`L ≤ 12`, `p ≤ 18`),
   exhaustive convergence through `10,000`, worked orbits, benchmarks, and negative controls.
-/

@[expose] public section

namespace XorCollatz

open Polynomial
open scoped BigOperators

/-! ### Core Definitions -/

/-- Odd-step XOR map `h(n) = (3n + 1) ⊕ (2n)`. -/
def h (n : ℕ) : ℕ :=
  (3 * n + 1) ^^^ (2 * n)

/-- Plain XOR Collatz map `T`. -/
def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else h n

/-- Shortcut XOR Collatz map `S`. -/
def S (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else h n / 2

/-- Binary bit length `bitLen n = ⌊log₂ n⌋ + 1` for `n ≥ 1`, and `0` for `n = 0`. -/
def bitLen (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.log2 n + 1

/-- The `11`-regime: `x ≥ 3` whose top two binary digits are `11`. -/
def in11Regime (x : ℕ) : Prop :=
  3 ≤ x ∧ 3 * 2 ^ (bitLen x - 2) ≤ x ∧ x < 2 ^ bitLen x

/-- Membership in the trivial `3`-cycle `{3, 12, 6}`. -/
def InTrivialLoop (n : ℕ) : Prop :=
  n = 3 ∨ n = 12 ∨ n = 6

/-- Positive periodic point of `T` of period `p ≥ 1`. -/
def IsCycle (x p : ℕ) : Prop :=
  1 ≤ x ∧ 1 ≤ p ∧ T^[p] x = x

/-- Positive periodic point of the shortcut map `S` of period `L ≥ 1`. -/
def IsShortcutCycle (x L : ℕ) : Prop :=
  1 ≤ x ∧ 1 ≤ L ∧ S^[L] x = x

/-- Predicate expressing that the `T`-orbit of `n` reaches `3`. -/
def ReachesThree (n : ℕ) : Prop :=
  ∃ t : ℕ, T^[t] n = 3

/-- Bitwise difference `b & ¬a`. -/
def bitDiff (b a : ℕ) : ℕ :=
  b &&& (a ^^^ b)

/-- `2`-adic valuation `v₂(m)` (with `v₂(0) = 0`). -/
def v2 (m : ℕ) : ℕ :=
  if h0 : m = 0 then 0
  else if m % 2 = 0 then v2 (m / 2) + 1
  else 0
termination_by m
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h0) Nat.one_lt_two

/-- Opening `k`-bit shortcut parity vector `P_k(n) ∈ {0, 1}^k`. -/
def parityVec (k n : ℕ) : Fin k → Bool :=
  fun i => decide ((S^[i.val] n) % 2 = 1)

/-- Parity vector viewed on `ZMod (2 ^ k)`. -/
def parityVecZMod (k : ℕ) (z : ZMod (2 ^ k)) : Fin k → Bool :=
  parityVec k z.val

/-- Number of odd `T`-steps among the first `N` steps from `x`. -/
def oddSteps (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | N + 1 => oddSteps x N + if (T^[N] x) % 2 = 1 then 1 else 0

/-- Number of even `T`-steps among the first `N` steps from `x`. -/
def evenSteps (x N : ℕ) : ℕ :=
  N - oddSteps x N

/-- Number of odd `S`-steps among the first `L` steps from `x`. -/
def shortcutOddSteps (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => shortcutOddSteps x L + if (S^[L] x) % 2 = 1 then 1 else 0

/-- Number of even `S`-steps among the first `L` steps from `x`. -/
def shortcutEvenSteps (x L : ℕ) : ℕ :=
  L - shortcutOddSteps x L

/-- Alternating-bit start `A k = (4^k - 1) / 3`. -/
def A (k : ℕ) : ℕ :=
  (4 ^ k - 1) / 3

/-- Auxiliary map `g(b) = ((3b + 2) ⊕ (2b)) ⊕ 1`. -/
def g (b : ℕ) : ℕ :=
  ((3 * b + 2) ^^^ (2 * b)) ^^^ 1

/-- Evaluation of a polynomial over `ZMod 2` at `16`. -/
def eval16 (P : Polynomial (ZMod 2)) : ℕ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).val * 16 ^ i

/-- Base-16 embedding `Φ(P) = 6 · P(16)`. -/
def Phi (P : Polynomial (ZMod 2)) : ℕ :=
  6 * eval16 P

/-- Polynomial iterates `D_0 = 0`, `D_{k+1} = (X + 1) D_k + 1` over `ZMod 2`. -/
noncomputable def D (k : ℕ) : Polynomial (ZMod 2) :=
  Nat.rec 0 (fun _ acc => (X + 1) * acc + 1) k

/-- Swapped-order companion map `Ttilde`. -/
def Ttilde (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (n ^^^ (2 * n)) + 1

/-- First swapped loop `{1, 4, 2}`. -/
def InSwappedLoop1 (n : ℕ) : Prop :=
  n = 1 ∨ n = 4 ∨ n = 2

/-- Second swapped loop `{3, 6}`. -/
def InSwappedLoop3 (n : ℕ) : Prop :=
  n = 3 ∨ n = 6

/-! ### Compared Headline Theorem Statements -/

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
      Function.Bijective (parityVecZMod k)) := by
  sorry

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
      shortcutEvenSteps x L = shortcutOddSteps x L) := by
  sorry

theorem paper_prop3_mersenne_collapse :
    (∀ m : ℕ, 1 ≤ m → h (2 ^ m - 1) = 3 * 2 ^ m) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ t : ℕ, 1 ≤ t → t ≤ m →
      T^[t] (2 ^ m - 1) = 3 * 2 ^ (m + 1 - t) ∧ 3 < T^[t] (2 ^ m - 1)) ∧
    (∀ m : ℕ, 1 ≤ m → T^[m + 1] (2 ^ m - 1) = 3) := by
  sorry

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
      (∀ t ≤ 2, T^[t] 1 ≤ 6) ∧ (2 ≠ 8 * 1 - 3) ∧ (6 ≠ 3 * 2 ^ (4 * 1 - 2))) := by
  sorry

theorem paper_thm5_swapped :
    (∀ n t₁ t₂ : ℕ, 1 ≤ n → t₁ ≤ t₂ → (Ttilde^[t₂] n) % 2 = 1 →
      bitLen (Ttilde^[t₂] n) ≤ bitLen (Ttilde^[t₁] n)) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, InSwappedLoop1 (Ttilde^[t] n) ∨ InSwappedLoop3 (Ttilde^[t] n)) ∧
    (∀ x p : ℕ, 1 ≤ x → 1 ≤ p → Ttilde^[p] x = x → InSwappedLoop1 x ∨ InSwappedLoop3 x) ∧
    (Ttilde 1 = 4 ∧ Ttilde 4 = 2 ∧ Ttilde 2 = 1 ∧ Ttilde 3 = 6 ∧ Ttilde 6 = 3) := by
  sorry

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
    (Ttilde^[3] 1 = 1 ∧ Ttilde^[2] 3 = 3 ∧ ∀ t : ℕ, Ttilde^[t] 1 ≠ 3) := by
  sorry

end XorCollatz
