/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XorCollatz.Defs
public import XorCollatz.Walk11Regime
public import XorCollatz.Mersenne
public import XorCollatz.Alternating
public import XorCollatz.Swapped

import Mathlib.Tactic

/-!
# Worked Examples, Negative-Mutation Controls, and Pure-Kernel Convergence Sweep

Formalizes in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`):

1. **Worked examples (introductory examples, Table 1, Proposition 6 part 3):**
   - The `3`-cycle `3 → 12 → 6 → 3`.
   - `h(25) = 126` (`3 * 25 + 1 = 76`, `2 * 25 = 50`).
   - Full `13`-step orbit of `5`: `5 → 26 → 13 → 50 → 25 → 126 → 63 → 192 → 96 → 48 → 24 → 12 → 6 → 3`
     (entering `{3, 6, 12}` at step `11`, reaching `3` at step `13`, `4` odd steps, `9` halvings,
     global peak `192` at step `7`, plus Table 1 odd steps `5, 13, 25, 63`).
   - Section 1 Python box (`2^16 - 1` reaches `3` in `17` steps).
   - Orbit checkpoints for three benchmark starts from Proposition 6: `n = 179,477`
     (`T^[143] = 12`, `T^[145] = 3`), `n = 87,381 = A_9` (`T^[74] = 68,719,476,732`,
     `T^[111] = 3`), and `n = 764,837` (`T^[157] = 12`, `T^[159] = 3`, `47` odd steps,
     `T^[38] = 67,712,054,028`). The sweep-wide extremal rankings that single out these starts
     (longest entry, largest peak) are external computational observations from the companion
     materials and are not proved here.
2. **All 4 negative-mutation controls** from the companion verification script.
3. **Pure-kernel exhaustive convergence sweep (`1 ≤ n ≤ 10,000`):** every integer `1 ≤ n ≤ 10,000`
   reaches `3` under `T`, proved via sound fuel-bounded descent and strong induction.
-/

@[expose] public section

namespace XorCollatz

/-! ## Section 1: Worked Examples (`n = 3, 25, 5`, Table 1, Python Box, Benchmarks) -/

/-- Odd step from `n = 25`: `3 * 25 + 1 = 76`, `2 * 25 = 50`, `h(25) = 126`. -/
theorem example_25 : 3 * 25 + 1 = 76 ∧ 2 * 25 = 50 ∧ h 25 = 126 ∧ T 25 = 126 := by
  decide

/-- Table 1: the four odd steps along the orbit of `5`. -/
theorem table1_odd_steps :
    h 5 = 26 ∧ h 13 = 50 ∧ h 25 = 126 ∧ h 63 = 192 := by
  decide

/-- Full 13-step orbit of `n = 5` down to `3`. -/
theorem orbit5_values :
    T^[0] 5 = 5 ∧ T^[1] 5 = 26 ∧ T^[2] 5 = 13 ∧ T^[3] 5 = 50 ∧
    T^[4] 5 = 25 ∧ T^[5] 5 = 126 ∧ T^[6] 5 = 63 ∧ T^[7] 5 = 192 ∧
    T^[8] 5 = 96 ∧ T^[9] 5 = 48 ∧ T^[10] 5 = 24 ∧ T^[11] 5 = 12 ∧
    T^[12] 5 = 6 ∧ T^[13] 5 = 3 := by
  decide

/-- `5` enters `{3, 6, 12}` at step `11` (at `12`) and reaches `3` at step `13`, with `4` odd
steps, `9` halvings, and global peak `192` at step `7`. -/
theorem orbit5_summary :
    T^[11] 5 = 12 ∧
    (∀ t : ℕ, t < 11 → ¬ InTrivialLoop (T^[t] 5)) ∧
    T^[13] 5 = 3 ∧
    (∀ t : ℕ, t < 13 → T^[t] 5 ≠ 3) ∧
    oddSteps 5 13 = 4 ∧
    evenSteps 5 13 = 9 ∧
    T^[7] 5 = 192 ∧
    (∀ t : ℕ, T^[t] 5 ≤ 192) := by
  refine ⟨by decide, ?_, by decide, ?_, by decide, by decide, by decide, ?_⟩
  · intro t ht
    interval_cases t <;> decide
  · intro t ht
    interval_cases t <;> decide
  · intro t
    by_cases hle : t ≤ 13
    · interval_cases t <;> decide
    · have hsplit : t = (t - 13) + 13 := by omega
      rw [hsplit, Function.iterate_add_apply, show T^[13] 5 = 3 by decide]
      have hloop := T_iterate_inTrivialLoop (Or.inl rfl) (t - 13)
      rcases hloop with h3 | h12 | h6 <;> omega

/-- Section 1 Python box assertions: `3 → 12 → 6 → 3`, `T(25) = 126`, `5` reaches `3` in `13`
steps, and `2^16 - 1` reaches `3` in `17` steps. -/
theorem section1_python_box :
    T 3 = 12 ∧ T 12 = 6 ∧ T 6 = 3 ∧
    T 25 = 126 ∧ T^[13] 5 = 3 ∧
    T^[17] (2 ^ 16 - 1) = 3 := by
  refine ⟨T_three, T_twelve, T_six, by decide, by decide, ?_⟩
  exact mersenne_reaches_three (m := 16) (by omega)

/-- Additivity of `oddSteps` along a `T`-orbit. -/
theorem oddSteps_add (x a b : ℕ) :
    oddSteps x (a + b) = oddSteps x a + oddSteps (T^[a] x) b := by
  induction b with
  | zero => simp [oddSteps]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [oddSteps]
    rw [ih, add_assoc]
    congr 1
    have heq : T^[a + b] x = T^[b] (T^[a] x) := by
      rw [add_comm, Function.iterate_add_apply]
    rw [heq]

/-- Eager one-step orbit tracker `(x, oddCount) ↦ (T x, oddCount + [x odd])` keeping kernel
thunk depth `O(1)`. -/
def stepTrack (st : ℕ × ℕ) : ℕ × ℕ :=
  let x := st.1
  let o := st.2
  let y := T x
  let o' := o + if x % 2 = 1 then 1 else 0
  match y, o' with
  | 0, 0 => (0, 0)
  | 0, b + 1 => (0, b + 1)
  | a + 1, 0 => (a + 1, 0)
  | a + 1, b + 1 => (a + 1, b + 1)

theorem stepTrack_eq (x o : ℕ) :
    stepTrack (x, o) = (T x, o + if x % 2 = 1 then 1 else 0) := by
  unfold stepTrack
  dsimp only
  cases T x <;> cases (o + if x % 2 = 1 then 1 else 0) <;> rfl

/-- Binary-tree iteration of `stepTrack` for `2^d` steps (`O(d)` recursion depth). -/
def runTrackPow2 : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, st => stepTrack st
  | d + 1, st =>
    match runTrackPow2 d st with
    | (a, b) => runTrackPow2 d (a, b)

theorem runTrackPow2_eq (d x o : ℕ) :
    runTrackPow2 d (x, o) = (T^[2 ^ d] x, o + oddSteps x (2 ^ d)) := by
  induction d generalizing x o with
  | zero =>
    by_cases h : x % 2 = 1 <;> simp [runTrackPow2, stepTrack_eq, oddSteps, h]
  | succ d ih =>
    unfold runTrackPow2
    rw [ih x o]
    dsimp only
    rw [ih (T^[2 ^ d] x) (o + oddSteps x (2 ^ d))]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; ring
    rw [hpow, Function.iterate_add_apply, oddSteps_add, add_assoc]

/-- Binary-decomposed orbit evaluator for `n * 2^d` steps (`n < 2^fuel`). -/
def runTrackAux : ℕ → ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, _, st => st
  | fuel + 1, d, n, st =>
    if n = 0 then st
    else if n % 2 = 1 then
      match runTrackPow2 d st with
      | (a, b) => runTrackAux fuel (d + 1) (n / 2) (a, b)
    else
      runTrackAux fuel (d + 1) (n / 2) st

theorem runTrackAux_eq (fuel d n x o : ℕ) (hn : n < 2 ^ fuel) :
    runTrackAux fuel d n (x, o) = (T^[n * 2 ^ d] x, o + oddSteps x (n * 2 ^ d)) := by
  induction fuel generalizing d n x o with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    simp [runTrackAux, oddSteps]
  | succ fuel ih =>
    unfold runTrackAux
    by_cases hn0 : n = 0
    · subst hn0; simp [oddSteps]
    · simp only [hn0, ↓reduceIte]
      have hhalf : n / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hn; omega
      by_cases ho : n % 2 = 1
      · simp only [ho, ↓reduceIte]
        rw [runTrackPow2_eq]
        dsimp only
        rw [ih (d + 1) (n / 2) (T^[2 ^ d] x) (o + oddSteps x (2 ^ d)) hhalf]
        have hmul : n * 2 ^ d = 2 ^ d + (n / 2) * 2 ^ (d + 1) := by
          have hn_split : n = 2 * (n / 2) + 1 := by omega
          conv_lhs => rw [hn_split]
          rw [Nat.pow_succ]
          ring
        rw [hmul, add_comm (2 ^ d), Function.iterate_add_apply, add_comm ((n / 2) * 2 ^ (d + 1)),
          oddSteps_add, add_assoc]
      · simp only [ho, ↓reduceIte]
        rw [ih (d + 1) (n / 2) x o hhalf]
        have hmul : n * 2 ^ d = (n / 2) * 2 ^ (d + 1) := by
          have hn_split : n = 2 * (n / 2) := by omega
          conv_lhs => rw [hn_split]
          rw [Nat.pow_succ]
          ring
        rw [hmul]

/-- Evaluate `(T^[n] x, oddSteps x n)` in `O(log n)` recursion depth for `n < 1024`. -/
def runTrack (n x : ℕ) : ℕ × ℕ :=
  runTrackAux 10 0 n (x, 0)

theorem runTrack_eq {n : ℕ} (hn : n < 1024) (x : ℕ) :
    runTrack n x = (T^[n] x, oddSteps x n) := by
  unfold runTrack
  have h := runTrackAux_eq 10 0 n x 0 (by omega)
  simpa using h

/-- Benchmark `n = 179,477`: orbit checkpoints `T^[40] = 4,231,065,648`, `T^[143] = 12`,
`T^[145] = 3`, and `43` odd steps among the first `143`. The companion sweep reports this start
as the longest entry into `{3, 6, 12}` for `n ≤ 2^18` and step `40` as its peak; those rankings
are external computational observations, not established by this theorem. -/
theorem benchmark_179477 :
    T^[40] 179477 = 4231065648 ∧
    T^[143] 179477 = 12 ∧
    T^[145] 179477 = 3 ∧
    oddSteps 179477 143 = 43 := by
  have h40 : (runTrack 40 179477).1 = 4231065648 := by decide
  have h143 : runTrack 143 179477 = (12, 43) := by decide
  have h145 : (runTrack 145 179477).1 = 3 := by decide
  rw [runTrack_eq (by omega)] at h40
  rw [runTrack_eq (by omega)] at h143
  rw [runTrack_eq (by omega)] at h145
  dsimp only at h40 h145
  rcases Prod.mk.inj h143 with ⟨h143a, h143b⟩
  exact ⟨h40, h143a, h145, h143b⟩

/-- Benchmark `n = 87,381 = A_9`: orbit checkpoints `T^[74] = 68,719,476,732`, `T^[109] = 12`,
and `T^[111] = 3`. The companion sweep reports this start as having the largest peak for
`n ≤ 2^18`; that ranking is an external computational observation, not established by this
theorem. -/
theorem benchmark_87381 :
    A 9 = 87381 ∧
    T^[74] 87381 = 68719476732 ∧
    T^[109] 87381 = 12 ∧
    T^[111] 87381 = 3 := by
  have hA : A 9 = 87381 := by decide
  have h74 : (runTrack 74 87381).1 = 68719476732 := by decide
  have h109 : (runTrack 109 87381).1 = 12 := by decide
  have h111 : (runTrack 111 87381).1 = 3 := by decide
  rw [runTrack_eq (by omega)] at h74
  rw [runTrack_eq (by omega)] at h109
  rw [runTrack_eq (by omega)] at h111
  dsimp only at h74 h109 h111
  exact ⟨hA, h74, h109, h111⟩

/-- Benchmark `n = 764,837`: orbit checkpoints `T^[38] = 67,712,054,028`, `T^[157] = 12`,
`T^[159] = 3`, and `47` odd steps among the first `157`. The companion sweep reports this start
as the longest entry into `{3, 6, 12}` for `n ≤ 10^6` and step `38` as its peak; those rankings
are external computational observations, not established by this theorem. -/
theorem benchmark_764837 :
    T^[38] 764837 = 67712054028 ∧
    T^[157] 764837 = 12 ∧
    T^[159] 764837 = 3 ∧
    oddSteps 764837 157 = 47 := by
  have h38 : (runTrack 38 764837).1 = 67712054028 := by decide
  have h157 : runTrack 157 764837 = (12, 47) := by decide
  have h159 : (runTrack 159 764837).1 = 3 := by decide
  rw [runTrack_eq (by omega)] at h38
  rw [runTrack_eq (by omega)] at h157
  rw [runTrack_eq (by omega)] at h159
  dsimp only at h38 h159
  rcases Prod.mk.inj h157 with ⟨h157a, h157b⟩
  exact ⟨h38, h157a, h159, h157b⟩

/-! ## Section 2: Four Negative-Mutation Controls -/

/-- Mutation 1: dropping carries `((2n ⊕ (n + 1)) ⊕ 2n)` returns `n + 1` identically, breaking
both `h(3) = 12` and `h(25) = 126`. -/
theorem mutation1_no_carries_trivial :
    (∀ n : ℕ, ((2 * n) ^^^ (n + 1)) ^^^ (2 * n) = n + 1) ∧
    (((2 * 3) ^^^ (3 + 1)) ^^^ (2 * 3) ≠ 12) ∧
    (((2 * 25) ^^^ (25 + 1)) ^^^ (2 * 25) ≠ 126) := by
  refine ⟨fun n => ?_, by decide, by decide⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_xor]
  cases (2 * n).testBit i <;> cases (n + 1).testBit i <;> rfl

/-- Mutation 2: `k = 1` (`j = 0`, `A_1 = 1`) departs from the `j ≥ 1` first-hit formula: it
reaches `3` in `2` steps rather than `8k - 3 = 5`, with maximum `6` (not `3 * 2^(4k - 2) = 12`)
through this first hit of `3`. Its global orbit maximum is `12`, attained on the cycle
`3 → 12 → 6 → 3` and recurring, so not strict (direct computation, not part of this
theorem's statement). -/
theorem mutation2_alternating_k1_exception :
    A 1 = 1 ∧ T^[2] 1 = 3 ∧ (2 ≠ 8 * 1 - 3) ∧ (T 1 = 6) ∧ (6 ≠ 3 * 2 ^ (4 * 1 - 2)) := by
  decide

/-- Mutation 3: the `+2` bit-length step fails outside the `11`-regime: `n = 9 = 1001₂` is
outside the `11`-regime and `h(9) = 14 = 1110₂` has `bitLen (h 9) = 4 ≠ bitLen 9 + 2`. -/
theorem mutation3_outside_11Regime_fails_walk :
    ¬ in11Regime 9 ∧ h 9 = 14 ∧ bitLen 9 = 4 ∧ bitLen (h 9) = 4 ∧
    bitLen (h 9) ≠ bitLen 9 + 2 := by
  decide

/-- Mutation 4: the swapped-order companion `Ttilde` splits into TWO disjoint cycles
`1 → 4 → 2 → 1` and `3 → 6 → 3` (no iterate of `1` ever equals `3`). -/
theorem mutation4_swapped_two_disjoint_loops :
    Ttilde^[3] 1 = 1 ∧ Ttilde^[2] 3 = 3 ∧ ∀ t : ℕ, Ttilde^[t] 1 ≠ 3 := by
  refine ⟨by decide, by decide, fun t => ?_⟩
  have hloop := Ttilde_iterate_loop1 (Or.inl rfl) t
  rcases hloop with h1 | h4 | h2 <;> omega

/-! ## Section 3: Pure-Kernel Convergence Sweep (`1 ≤ n ≤ 10,000`) -/

/-- Eager one-step descent tracker: `0` is a sentinel meaning "already strictly descended below
`target` in `≥ 1` step"; otherwise returns `T x` (or `0` if `T x < target`). -/
def descendStep (target x : ℕ) : ℕ :=
  match x with
  | 0 => 0
  | _ + 1 =>
    match T x with
    | 0 => 0
    | y + 1 => if y + 1 < target then 0 else y + 1

/-- Binary-tree descent checker running up to `2^d` plain steps with `O(d)` recursion depth
and `O(1)` thunk depth. -/
def descendPow2 (target : ℕ) : ℕ → ℕ → ℕ
  | 0, x => descendStep target x
  | d + 1, x =>
    match descendPow2 target d x with
    | 0 => 0
    | y + 1 => descendPow2 target d (y + 1)

/-- Soundness invariant for `descendStep` and `descendPow2`. -/
def DescInv (target x0 res : ℕ) : Prop :=
  (res = 0 → ∃ t : ℕ, 1 ≤ t ∧ T^[t] x0 < target) ∧
  (res ≠ 0 → ∃ t : ℕ, T^[t] x0 = res)

theorem descendStep_inv {target x0 x : ℕ} (ht : 1 ≤ target) (hx : DescInv target x0 x) :
    DescInv target x0 (descendStep target x) := by
  cases x with
  | zero =>
    unfold descendStep
    exact ⟨fun _ => hx.1 rfl, fun h => absurd rfl h⟩
  | succ k =>
    unfold descendStep
    rcases hx.2 (Nat.succ_ne_zero k) with ⟨t, ht_eq⟩
    cases hT : T (k + 1) with
    | zero =>
      refine ⟨fun _ => ⟨t + 1, by omega, ?_⟩, fun h => absurd rfl h⟩
      rw [Function.iterate_succ_apply', ht_eq, hT]
      omega
    | succ y =>
      by_cases hlt : y + 1 < target
      · simp only [hlt, ↓reduceIte]
        refine ⟨fun _ => ⟨t + 1, by omega, ?_⟩, fun h => absurd rfl h⟩
        rw [Function.iterate_succ_apply', ht_eq, hT]
        exact hlt
      · simp only [hlt, ↓reduceIte]
        refine ⟨fun h => absurd h (Nat.succ_ne_zero y), fun _ => ⟨t + 1, ?_⟩⟩
        rw [Function.iterate_succ_apply', ht_eq, hT]

theorem descendPow2_inv (target x0 : ℕ) (ht : 1 ≤ target) :
    ∀ (d x : ℕ), DescInv target x0 x → DescInv target x0 (descendPow2 target d x) := by
  intro d
  induction d with
  | zero =>
    intro x hx
    exact descendStep_inv ht hx
  | succ d ih =>
    intro x hx
    unfold descendPow2
    have h1 := ih x hx
    cases hr : descendPow2 target d x with
    | zero =>
      rw [hr] at h1
      exact h1
    | succ y =>
      rw [hr] at h1
      exact ih (y + 1) h1

theorem descendPow2_sound {target d : ℕ} (ht : 1 ≤ target)
    (h : descendPow2 target d target = 0) :
    ∃ t : ℕ, 1 ≤ t ∧ T^[t] target < target := by
  have hinit : DescInv target target target :=
    ⟨fun h0 => by omega, fun _ => ⟨0, rfl⟩⟩
  exact (descendPow2_inv target target ht d target hinit).1 h

/-- Binary-tree range checker verifying that every odd number `2 * k + 1` for
`k₀ ≤ k < k₀ + 2^d` strictly descends below itself within `2^fuel` steps. -/
def checkOddPow2 (fuel : ℕ) : ℕ → ℕ → Bool
  | 0, k => descendPow2 (2 * k + 1) fuel (2 * k + 1) == 0
  | d + 1, k => checkOddPow2 fuel d k && checkOddPow2 fuel d (k + 2 ^ d)

theorem checkOddPow2_sound (fuel : ℕ) :
    ∀ (d k₀ : ℕ), checkOddPow2 fuel d k₀ = true →
      ∀ k : ℕ, k₀ ≤ k → k < k₀ + 2 ^ d →
        ∃ t : ℕ, 1 ≤ t ∧ T^[t] (2 * k + 1) < 2 * k + 1 := by
  intro d
  induction d with
  | zero =>
    intro k₀ h k hk1 hk2
    have heq : k = k₀ := by omega
    subst heq
    unfold checkOddPow2 at h
    exact descendPow2_sound (by omega) (eq_of_beq h)
  | succ d ih =>
    intro k₀ h k hk1 hk2
    unfold checkOddPow2 at h
    rw [Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; ring
    by_cases hlt : k < k₀ + 2 ^ d
    · exact ih k₀ h.1 k hk1 hlt
    · exact ih (k₀ + 2 ^ d) h.2 k (by omega) (by omega)

-- Ten pure-kernel binary-tree blocks (`10 * 512 = 5,120` odd starts covering `5 ≤ n ≤ 10,243`).
theorem odd_descent_block_0 : checkOddPow2 7 9 2 = true := by decide
theorem odd_descent_block_1 : checkOddPow2 7 9 514 = true := by decide
theorem odd_descent_block_2 : checkOddPow2 7 9 1026 = true := by decide
theorem odd_descent_block_3 : checkOddPow2 7 9 1538 = true := by decide
theorem odd_descent_block_4 : checkOddPow2 7 9 2050 = true := by decide
theorem odd_descent_block_5 : checkOddPow2 7 9 2562 = true := by decide
theorem odd_descent_block_6 : checkOddPow2 7 9 3074 = true := by decide
theorem odd_descent_block_7 : checkOddPow2 7 9 3586 = true := by decide
theorem odd_descent_block_8 : checkOddPow2 7 9 4098 = true := by decide
theorem odd_descent_block_9 : checkOddPow2 7 9 4610 = true := by decide

theorem odd_descent_le_10000 {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k < 5122) :
    ∃ t : ℕ, 1 ≤ t ∧ T^[t] (2 * k + 1) < 2 * k + 1 := by
  by_cases h0 : k < 514
  · exact checkOddPow2_sound 7 9 2 odd_descent_block_0 k hk1 h0
  · by_cases h1 : k < 1026
    · exact checkOddPow2_sound 7 9 514 odd_descent_block_1 k (by omega) h1
    · by_cases h2 : k < 1538
      · exact checkOddPow2_sound 7 9 1026 odd_descent_block_2 k (by omega) h2
      · by_cases h3 : k < 2050
        · exact checkOddPow2_sound 7 9 1538 odd_descent_block_3 k (by omega) h3
        · by_cases h4 : k < 2562
          · exact checkOddPow2_sound 7 9 2050 odd_descent_block_4 k (by omega) h4
          · by_cases h5 : k < 3074
            · exact checkOddPow2_sound 7 9 2562 odd_descent_block_5 k (by omega) h5
            · by_cases h6 : k < 3586
              · exact checkOddPow2_sound 7 9 3074 odd_descent_block_6 k (by omega) h6
              · by_cases h7 : k < 4098
                · exact checkOddPow2_sound 7 9 3586 odd_descent_block_7 k (by omega) h7
                · by_cases h8 : k < 4610
                  · exact checkOddPow2_sound 7 9 4098 odd_descent_block_8 k (by omega) h8
                  · exact checkOddPow2_sound 7 9 4610 odd_descent_block_9 k (by omega) hk2

/-- **Pure-kernel convergence sweep (`1 ≤ n ≤ 10,000`):** every integer `1 ≤ n ≤ 10,000`
eventually reaches `3` (and hence the `3 → 12 → 6 → 3` loop) under `T`. -/
theorem all_reach_three_le_10000 : ∀ n : ℕ, 1 ≤ n → n ≤ 10000 → ReachesThree n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1 hnle
    by_cases h1 : n = 1
    · subst h1; exact ⟨2, by decide⟩
    · by_cases h2 : n = 2
      · subst h2; exact ⟨3, by decide⟩
      · by_cases h3 : n = 3
        · subst h3; exact ⟨0, rfl⟩
        · by_cases he : n % 2 = 0
          · have hlt : T n < n := by rw [T_even he]; omega
            have hpos : 1 ≤ T n := T_pos hn1
            rcases ih (T n) hlt hpos (by omega) with ⟨t, ht⟩
            exact ⟨t + 1, by simpa [Function.iterate_succ_apply] using ht⟩
          · have ho : n = 2 * (n / 2) + 1 := by omega
            have hk1 : 2 ≤ n / 2 := by omega
            have hk2 : n / 2 < 5122 := by omega
            rcases odd_descent_le_10000 hk1 hk2 with ⟨t₁, _, ht₁⟩
            rw [← ho] at ht₁
            have hpos : 1 ≤ T^[t₁] n := T_iterate_pos hn1 t₁
            rcases ih (T^[t₁] n) ht₁ hpos (by omega) with ⟨t₂, ht₂⟩
            exact ⟨t₂ + t₁, by rw [Function.iterate_add_apply]; exact ht₂⟩

/-- Corollary: every integer `1 ≤ n ≤ 1,000` reaches `3` under `T`. -/
theorem all_reach_three_le_1000 {n : ℕ} (hn1 : 1 ≤ n) (hnle : n ≤ 1000) : ReachesThree n :=
  all_reach_three_le_10000 n hn1 (by omega)

end XorCollatz
