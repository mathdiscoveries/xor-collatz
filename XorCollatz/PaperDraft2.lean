/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XorCollatz.Defs
public import XorCollatz.ParityAndCarry
public import XorCollatz.Walk11Regime
public import XorCollatz.Mersenne
public import XorCollatz.Alternating
public import XorCollatz.Swapped
public import XorCollatz.CycleExclusion
public import XorCollatz.Examples

import Mathlib.Tactic

/-!
# Draft 2 Headline Bundles for `xor-collatz` (`XorCollatz.PaperDraft2`)

Pure-kernel, 100% additive headline theorem bundles aligning Draft 2 Theorems 1--2,
Proposition 3, Theorems 4--5, and Proposition 6 one-to-one with the formal library
(`XorCollatz`, zero `sorry`, zero `native_decide`, standard 3 axioms only):

- `paper_thm1_parity_and_carry`: Theorem 1 (bit-level carry identity, `2`-adic valuation
  lower bound, `n + 5 ≤ h(n) ≤ 5n + 1`, and fair-parity bijection `ZMod (2^k) → (Fin k → Bool)`).
- `paper_thm2_walk_11_regime`: Theorem 2 (`11`-regime top-bit characterization, closure with
  exact `+2 / -1` bit-length walk, universal entry within `2 * bitLen n - 1`, exact drift
  formula `(3q - 1) * N` and its algebraic neutral point `q = 1/3` (plain-step odd share; a
  deterministic identity, not a probabilistic theorem), and `2:1` cycle balance with
  induced even-period balanced shortcut cycle).
- `paper_prop3_mersenne_collapse`: Proposition 3 (`h(2^m - 1) = 3 * 2^m`, exact intermediate
  halving trajectory `3 * 2^(m + 1 - t) > 3`, and exact `(m + 1)`-step hitting time to `3`).
- `paper_thm4_alternating`: Theorem 4 (bit length `2k - 1` and `3 * A k + 1 = 4^k`, polynomial
  identity `X * D k = (X + 1)^k + 1`, base-16 nibble step `g(h(Phi P)) = Phi((X + 1)*P + 1)`,
  alternating `4k`-step climb to `6 * eval16 (D k)`, power-of-two strict global peak
  `3 * 2^(4k - 2)` at step `4k - 1`, first hit `8k - 3` to `3`, exact ratio
  `(27/4) / (1 - 2^(-2k))^2 → 27/4`, and sole `j = 0` exception `1 → 6 → 3`).
- `paper_thm5_swapped`: Theorem 5 (non-increasing odd bit lengths, universal entry into
  `{1, 4, 2}` or `{3, 6}`, complete cycle classification, and explicit cycle steps).
- `paper_prop6_kernel_verification`: Proposition 6 (pure-kernel short-cycle exclusion for
  shortcut `L ≤ 12` and plain `p ≤ 18`, exhaustive convergence `1 ≤ n ≤ 10,000`, worked
  examples `3, 25, 5`, Table 1, Python box, verified benchmark orbits `179477`, `87381 = A_9`,
  `764837`, and all four negative-mutation controls).
-/

@[expose] public section

namespace XorCollatz

open Polynomial

/-- **Draft 2 Theorem 1 (Fair-Parity Bijection and Carry Identity):**
1. Bit-level semantics of `bitDiff b a` (`b & ¬a`);
2. For every odd `n ≥ 1`, `h(n)` is even, satisfies `h(n) = (n + 1) + 2 * bitDiff (2n) (3n + 1)`
   (equivalently `(n + 1) + 2 * (2n - ((3n + 1) & 2n))`), `(n + 1) + 2^(v2(n + 1) + 1) ≤ h(n)`,
   and `n + 5 ≤ h(n) ≤ 5n + 1`;
3. For every `k ≥ 1`, `parityVec k n` depends only on `n mod 2^k`, agrees with
   `parityVecZMod k (n : ZMod (2^k))`, and induces a bijection `ZMod (2^k) → (Fin k → Bool)`. -/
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
      Function.Bijective (parityVecZMod k)) :=
  ⟨testBit_bitDiff,
   fun n hn => ⟨h_even_of_odd hn, h_carry_identity n, h_carry_identity_sub_and n,
     h_lower_bound_v2 hn, h_lower_bound hn, h_upper_bound n⟩,
   fun k hk => ⟨fun _ _ hnm => parityVec_mod_eq hnm,
     fun n => parityVecZMod_natCast k n,
     parityVec_bijective_zmod hk⟩⟩

/-- **Draft 2 Theorem 2 (The `11`-Regime and Exact Bit-Length Walk):**
1. Equivalence of `in11Regime x` with `3 ≤ x` and leading two binary digits `11`;
2. Closure of `in11Regime` under `T` with exact bit-length steps `+2` (odd) and `-1` (even);
3. Universal entry within at most `2 * bitLen n - 1` plain steps for every `n ≥ 1`;
4. Exact bit-length walk `2O - E = (3q - 1) * N` and its algebraic neutral point `q = 1/3`
   (plain-step odd share, matching evenly split shortcut parities; not a probabilistic theorem);
5. Every plain cycle `IsCycle x p` lies in `in11Regime` with `E = 2O`, `p = 3O` (`O ≥ 1`), and
   induces a balanced shortcut cycle of even shortcut length `2O`, and every shortcut cycle is
   balanced in `in11Regime`. -/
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
  refine ⟨in11Regime_iff_top_bits,
    fun x hx => ⟨in11Regime_T hx, bitLen_T_odd_of_in11 hx, bitLen_T_even_of_in11 hx⟩,
    fun _ hn => universal_entry_11Regime hn,
    fun _ N hx => bitLen_walk_in11 hx N,
    fun _ _ hx hN => bitLen_walk_drift_rat hx hN,
    fair_coin_drift_zero,
    fun x p hc => ?_,
    fun _ _ hsc => shortcutCycle_balanced hsc⟩
  have h11 := cycle_in_11Regime hc
  have hev := cycle_even_eq_two_odd hc
  rcases cycle_period_eq_three_odd hc with ⟨hp_eq, ho_pos⟩
  rcases exists_shortcutCycle_of_cycle hc with ⟨r, hr, L, hsc, h3L⟩
  have hL : L = 2 * oddSteps x p := by omega
  subst hL
  exact ⟨h11, hev, hp_eq, ho_pos, r, hr, hsc⟩

/-- **Draft 2 Proposition 3 (Mersenne Collapse):**
For every `m ≥ 1`, `h(2^m - 1) = 3 * 2^m`, every intermediate step `1 ≤ t ≤ m` satisfies
`T^[t] (2^m - 1) = 3 * 2^(m + 1 - t) > 3`, and `T^[m + 1] (2^m - 1) = 3` (returning to `3`
after `3` steps when `m = 2`). -/
theorem paper_prop3_mersenne_collapse :
    (∀ m : ℕ, 1 ≤ m → h (2 ^ m - 1) = 3 * 2 ^ m) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ t : ℕ, 1 ≤ t → t ≤ m →
      T^[t] (2 ^ m - 1) = 3 * 2 ^ (m + 1 - t) ∧ 3 < T^[t] (2 ^ m - 1)) ∧
    (∀ m : ℕ, 1 ≤ m → T^[m + 1] (2 ^ m - 1) = 3) :=
  ⟨fun _ hm => h_mersenne hm,
   fun _ hm _ ht1 htm => mersenne_orbit_before_three hm ht1 htm,
   fun _ hm => mersenne_reaches_three hm⟩

/-- **Draft 2 Theorem 4 (Alternating-Bit Climb and Hidden `𝔽₂[x]` Dynamics):**
1. For every `k ≥ 1`, `A k = (4^k - 1) / 3` has `bitLen (A k) = 2k - 1` and `3 * A k + 1 = 4^k`;
2. `X * D k = (X + 1)^k + 1` in `(ZMod 2)[X]` and `g (h (Phi P)) = Phi ((X + 1) * P + 1)`;
3. For every `k ≥ 1`, the first `4k` plain steps from `A k` alternate odd and even and arrive at
   `T^[4k] (A k) = S^[2k] (A k) = Phi (D k) = 6 * eval16 (D k)`;
4. For every `k = 2^j` (`j ≥ 1`), the orbit attains its strict global maximum `3 * 2^(4k - 2)`
   at plain step `4k - 1`, reaches `3` for the first time at plain step `8k - 3`, and has exact
   peak-to-square ratio `(27/4) / (1 - 2^(-2k))^2`, converging to `27/4` as `j → ∞`;
5. At the sole exception `j = 0` (`k = 1`), `A 1 = 1 → 6 → 3` reaches `3` in `2` steps with peak
   `6` along `0 ≤ t ≤ 2`. -/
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
  refine ⟨fun _ hk => ⟨bitLen_A hk, three_mul_A_add_one _⟩,
    X_mul_D,
    g_h_Phi,
    fun k hk => ?_,
    fun j hj => ?_,
    alternating_peak_ratio_tendsto,
    alternating_j0_exception⟩
  · have hcl := alternating_bitLen_climb hk
    have h4 := alternating_at_4k k
    exact ⟨fun s hs => ⟨(hcl s hs).1, (hcl s hs).2.1⟩, h4.1, h4.2.1, h4.2.2⟩
  · have h1 := alternating_two_pow_peak_and_three hj
    have h2 := alternating_two_pow_strict_peak_and_first_hit hj
    have hk : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    exact ⟨h1.1, h1.2.2, h2.1, h2.2, alternating_peak_ratio_eq hk⟩

/-- **Draft 2 Theorem 5 (Convergence of the Swapped-Order Companion):**
Along every `Ttilde`-orbit from `n ≥ 1`, odd iterates have non-increasing bit length, every
`n ≥ 1` enters either `1 → 4 → 2 → 1` or `3 → 6 → 3`, and every positive cycle lies in
`{1, 4, 2}` or `{3, 6}`. -/
theorem paper_thm5_swapped :
    (∀ n t₁ t₂ : ℕ, 1 ≤ n → t₁ ≤ t₂ → (Ttilde^[t₂] n) % 2 = 1 →
      bitLen (Ttilde^[t₂] n) ≤ bitLen (Ttilde^[t₁] n)) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, InSwappedLoop1 (Ttilde^[t] n) ∨ InSwappedLoop3 (Ttilde^[t] n)) ∧
    (∀ x p : ℕ, 1 ≤ x → 1 ≤ p → Ttilde^[p] x = x → InSwappedLoop1 x ∨ InSwappedLoop3 x) ∧
    (Ttilde 1 = 4 ∧ Ttilde 4 = 2 ∧ Ttilde 2 = 1 ∧ Ttilde 3 = 6 ∧ Ttilde 6 = 3) :=
  ⟨theorem5_swapped.1, theorem5_swapped.2.1, theorem5_swapped.2.2,
   ⟨Ttilde_one, Ttilde_four, Ttilde_two, Ttilde_three, Ttilde_six⟩⟩

/-- **Draft 2 Proposition 6 (Pure-Kernel Short-Cycle Exclusion, Local Convergence Sweep, Worked
Examples, Verified Benchmarks, and Mutation Controls):**
1. Pure-kernel exact `2`-adic column-automaton exclusion: no nontrivial shortcut cycle of length
   `1 ≤ L ≤ 12` (`x = 3 ∨ x = 6`) and no nontrivial plain cycle of period `1 ≤ p ≤ 18`
   (`InTrivialLoop x`), regardless of element magnitude;
2. Pure-kernel exhaustive convergence sweep: every positive integer `1 ≤ n ≤ 10,000` reaches `3`;
3. Worked examples and Section 1 Python box (`3 → 12 → 6 → 3`, `h(25) = 126`, Table 1 odd steps
   `5, 13, 25, 63`, full `13`-step orbit of `5` with entry at step `11`, `4` odd steps, `9`
   halvings, and global peak `192` at step `7`, plus `T^[17] (2^16 - 1) = 3`);
4. Verified benchmark orbit steps for `179,477`, `87,381 = A_9`, and `764,837`;
5. All four negative-mutation controls. -/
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
    (Ttilde^[3] 1 = 1 ∧ Ttilde^[2] 3 = 3 ∧ ∀ t : ℕ, Ttilde^[t] 1 ≠ 3) :=
  ⟨fun _ _ hcyc hL => no_nontrivial_shortcut_cycle_le_12 hcyc hL,
   fun _ _ hc hp => no_nontrivial_cycle_le_18 hc hp,
   all_reach_three_le_10000,
   ⟨T_three, T_twelve, T_six, isCycle_three, isShortcutCycle_three⟩,
   example_25,
   table1_odd_steps,
   orbit5_values,
   orbit5_summary,
   section1_python_box.2.2.2.2.2,
   benchmark_179477,
   benchmark_87381,
   benchmark_764837,
   mutation1_no_carries_trivial,
   mutation2_alternating_k1_exception,
   mutation3_outside_11Regime_fails_walk,
   mutation4_swapped_two_disjoint_loops⟩

end XorCollatz
