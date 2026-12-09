/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XorCollatz.Parity

/-!
# Theorem 2: The `11`-Regime and the Exact Bit-Length Walk

* `regime_step`: the `11`-regime is closed under `T`, with `ℓ(T x) = ℓ(x) + 2` for odd `x`
  and `ℓ(T x) = ℓ(x) - 1` for even `x`;
* `entry`: every `n ≥ 1` enters the `11`-regime within `2 ℓ(n) - 1` plain steps;
* `walk_balance`: after entry, `N` plain steps with `O` odd steps and `E = N - O`
  halvings change the bit length by exactly `2O - E`;
* `cycle_regime`, `cycle_balance`: every cycle of `T` on `ℤ_{≥1}` lies in the
  `11`-regime and satisfies `E = 2O` (plain length `3O`);
* `S_cycle_even`: every cycle of the shortcut map `S` on `ℤ_{≥1}` has length `2O`,
  twice its number of odd shortcut steps.
-/

@[expose] public section

namespace XorCollatz

theorem pow_add_two (L : Nat) : 2 ^ (L + 2) = 4 * 2 ^ L := by
  rw [Nat.pow_succ, Nat.pow_succ]; omega

theorem pow_add_one (L : Nat) : 2 ^ (L + 1) = 2 * 2 ^ L := Nat.pow_succ'

/-- If `3n + 1 ∈ [2^(L+1), 3·2^L)` and `2n ∈ [2^L, 2^(L+1))`, then `(3n + 1) ⊕ 2n`
starts with the binary digits `11` at bit length `L + 2`. -/
theorem xor_to_regime (L a b : Nat) (ha1 : 2 * 2 ^ L ≤ a) (ha2 : a < 3 * 2 ^ L)
    (hb1 : 2 ^ L ≤ b) (hb2 : b < 2 * 2 ^ L) :
    3 * 2 ^ L ≤ a ^^^ b ∧ a ^^^ b < 4 * 2 ^ L := by
  have ea : a = 2 ^ L * 2 + (a - 2 * 2 ^ L) := by omega
  have eb : b = 2 ^ L * 1 + (b - 2 ^ L) := by omega
  have hx : (a - 2 * 2 ^ L) ^^^ (b - 2 ^ L) < 2 ^ L := Nat.xor_lt_two_pow (by omega) (by omega)
  rw [ea, eb, xor_block L 2 _ 1 _ (by omega) (by omega), show (2 : Nat) ^^^ 1 = 3 by decide]
  omega

/-- If `a, b ∈ [2^L, 2^(L+1))`, their leading bits cancel: `a ⊕ b < 2^L`. -/
theorem xor_drop (L a b : Nat) (ha1 : 2 ^ L ≤ a) (ha2 : a < 2 * 2 ^ L)
    (hb1 : 2 ^ L ≤ b) (hb2 : b < 2 * 2 ^ L) : a ^^^ b < 2 ^ L := by
  have ea : a = 2 ^ L * 1 + (a - 2 ^ L) := by omega
  have eb : b = 2 ^ L * 1 + (b - 2 ^ L) := by omega
  have hx : (a - 2 ^ L) ^^^ (b - 2 ^ L) < 2 ^ L := Nat.xor_lt_two_pow (by omega) (by omega)
  rw [ea, eb, xor_block L 1 _ 1 _ (by omega) (by omega), Nat.xor_self, Nat.mul_zero,
    Nat.zero_add]
  exact hx

/-! ### Part 1: closure of the `11`-regime -/

theorem regime_step (x : Nat) (hx : InRegime11 x) :
    InRegime11 (T x) ∧ (x % 2 = 1 → bitLength (T x) = bitLength x + 2) ∧
      (x % 2 = 0 → bitLength (T x) + 1 = bitLength x) := by
  obtain ⟨h1, h2, hb⟩ := regime_bounds hx
  generalize hL : bitLength x - 2 = L at h1 h2
  have hbx : bitLength x = L + 2 := by omega
  have hpos := Nat.two_pow_pos L
  rcases Nat.mod_two_eq_zero_or_one x with he | ho
  · rw [T_even he]
    have hL1 : 1 ≤ L := by
      rcases Nat.eq_zero_or_pos L with h0 | h0
      · subst h0; rw [Nat.pow_zero] at h1 h2; omega
      · exact h0
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    rw [pow_add_one] at h1 h2
    have hpos' := Nat.two_pow_pos L'
    obtain ⟨r1, r2⟩ := regime_of (x := x / 2) (L := L') (by omega) (by rw [pow_add_two]; omega)
    exact ⟨r1, fun hx1 => by omega, fun _ => by omega⟩
  · rw [T_odd ho]
    obtain ⟨c1, c2⟩ := xor_to_regime (L + 2) (3 * x + 1) (2 * x)
      (by rw [pow_add_two]; omega) (by rw [pow_add_two]; omega)
      (by rw [pow_add_two]; omega) (by rw [pow_add_two]; omega)
    obtain ⟨r1, r2⟩ := regime_of (x := h x) (L := L + 2) c1 (by rw [pow_add_two]; exact c2)
    exact ⟨r1, fun _ => by omega, fun hx0 => by omega⟩

theorem regime_iter (x : Nat) (hx : InRegime11 x) : ∀ N, InRegime11 (Nat.repeat T N x) := by
  intro N
  induction N with
  | zero => exact hx
  | succ N ih => rw [repeat_succ]; exact (regime_step _ ih).1

/-! ### Part 2: universal entry -/

theorem bitLength_one : bitLength 1 = 1 :=
  bitLength_eq (n := 1) (L := 0) (by decide) (by decide)

theorem regime_six : InRegime11 6 := (regime_of (x := 6) (L := 1) (by decide) (by decide)).1

theorem entry_aux : ∀ N n : Nat, n ≤ N → 1 ≤ n →
    ∃ t, t ≤ 2 * bitLength n - 1 ∧ InRegime11 (Nat.repeat T t n) := by
  intro N
  induction N with
  | zero => intro n h1 h2; omega
  | succ N ih =>
    intro n hN hn
    by_cases hreg : InRegime11 n
    · exact ⟨0, by omega, hreg⟩
    by_cases h1 : n = 1
    · subst h1
      refine ⟨1, by have := bitLength_one; omega, ?_⟩
      show InRegime11 (T 1)
      rw [show T 1 = 6 by decide]
      exact regime_six
    have hspec := bitLength_spec hn
    generalize hl : bitLength n = l at hspec
    have hl2 : 2 ≤ l := by
      rcases hspec with ⟨_, s2⟩
      by_cases hc : l ≤ 1
      · have : n < 2 ^ 1 := Nat.lt_of_lt_of_le s2 (Nat.pow_le_pow_right (by decide) hc)
        rw [Nat.pow_one] at this
        omega
      · omega
    obtain ⟨K, rfl⟩ : ∃ K, l = K + 2 := ⟨l - 2, by omega⟩
    obtain ⟨s1, s2⟩ := hspec
    rw [show K + 2 - 1 = K + 1 by omega, pow_add_one] at s1
    rw [pow_add_two] at s2
    have hpos := Nat.two_pow_pos K
    -- outside the regime the leading digits are `10`
    have hlow : n < 3 * 2 ^ K := by
      by_cases hc : 3 * 2 ^ K ≤ n
      · exact absurd (regime_of (L := K) hc (by rw [pow_add_two]; omega)).1 hreg
      · omega
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have hlen : bitLength (n / 2) = K + 1 :=
        bitLength_eq (by omega) (by rw [pow_add_one]; omega)
      obtain ⟨t, ht, hreg'⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨t + 1, by omega, ?_⟩
      rw [repeat_succ', T_even he]
      exact hreg'
    · by_cases hbig : 8 * 2 ^ K ≤ 3 * n + 1
      · obtain ⟨c1, c2⟩ := xor_to_regime (K + 2) (3 * n + 1) (2 * n)
          (by rw [pow_add_two]; omega) (by rw [pow_add_two]; omega)
          (by rw [pow_add_two]; omega) (by rw [pow_add_two]; omega)
        refine ⟨1, by omega, ?_⟩
        show InRegime11 (T n)
        rw [T_odd ho]
        exact (regime_of (L := K + 2) c1 (by rw [pow_add_two]; exact c2)).1
      · have hd : h n < 4 * 2 ^ K := by
          have := xor_drop (K + 2) (3 * n + 1) (2 * n)
            (by rw [pow_add_two]; omega) (by rw [pow_add_two]; omega)
            (by rw [pow_add_two]; omega) (by rw [pow_add_two]; omega)
          rw [pow_add_two] at this
          exact this
        have hge := h_ge ho
        have hev := h_even ho
        have hm1 : 1 ≤ h n / 2 := by omega
        have hlen : bitLength (h n / 2) ≤ K + 1 :=
          bitLength_le_of_lt hm1 (by rw [pow_add_one]; omega)
        obtain ⟨t, ht, hreg'⟩ := ih (h n / 2) (by omega) hm1
        refine ⟨t + 2, by omega, ?_⟩
        rw [repeat_succ', repeat_succ', T_odd ho, T_even hev]
        exact hreg'

/-- Universal entry: every `n ≥ 1` reaches the `11`-regime within `2 ℓ(n) - 1` steps. -/
theorem entry (n : Nat) (hn : 1 ≤ n) :
    ∃ t, t ≤ 2 * bitLength n - 1 ∧ InRegime11 (Nat.repeat T t n) :=
  entry_aux n n (Nat.le_refl n) hn

/-! ### Part 3: exact balance after entry and on cycles -/

theorem oddSteps_zero (f : Nat → Nat) (x : Nat) : oddSteps f 0 x = 0 := rfl

theorem oddSteps_succ (f : Nat → Nat) (N x : Nat) :
    oddSteps f (N + 1) x = oddSteps f N x + (if Nat.repeat f N x % 2 = 1 then 1 else 0) := by
  unfold oddSteps
  rw [List.range_succ, List.countP_append]
  simp [List.countP_cons]

theorem oddSteps_succ' (f : Nat → Nat) (N x : Nat) :
    oddSteps f (N + 1) x = (if x % 2 = 1 then 1 else 0) + oddSteps f N (f x) := by
  unfold oddSteps
  rw [List.range_succ_eq_map, List.countP_cons, List.countP_map]
  have : ((fun i => Nat.repeat f i x % 2 == 1) ∘ Nat.succ) =
      (fun i => Nat.repeat f i (f x) % 2 == 1) := by
    funext i; simp [Function.comp, repeat_succ']
  rw [this]
  simp only [repeat_zero]
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;> simp [hx] <;> omega

theorem oddSteps_le (f : Nat → Nat) (N x : Nat) : oddSteps f N x ≤ N := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ N ih => rw [oddSteps_succ]; split <;> omega

theorem walk_balance (x : Nat) (hx : InRegime11 x) : ∀ N,
    bitLength (Nat.repeat T N x) + (N - oddSteps T N x) = bitLength x + 2 * oddSteps T N x := by
  intro N
  induction N with
  | zero => simp [oddSteps_zero, repeat_zero]
  | succ N ih =>
    have hle := oddSteps_le T N x
    have hy := regime_iter x hx N
    obtain ⟨_, hodd, heven⟩ := regime_step _ hy
    rw [oddSteps_succ, repeat_succ]
    rcases Nat.mod_two_eq_zero_or_one (Nat.repeat T N x) with he | ho
    · rw [ite_eq_right (by omega)]
      have := heven he
      omega
    · rw [ite_eq_left ho]
      have := hodd ho
      omega

theorem cycle_regime (x p : Nat) (hx : 1 ≤ x) (hp : 1 ≤ p) (hc : Nat.repeat T p x = x) :
    ∀ i, InRegime11 (Nat.repeat T i x) := by
  obtain ⟨t, -, ht⟩ := entry x hx
  have hreg : InRegime11 x := by
    have e : Nat.repeat T (p * t) x = x := repeat_mul_fixed T p x hc t
    have hle : t ≤ p * t := Nat.le_mul_of_pos_left t hp
    rw [← e, show p * t = (p * t - t) + t by omega, repeat_add]
    exact regime_iter _ ht _
  exact regime_iter x hreg

theorem cycle_balance (x p : Nat) (hx : 1 ≤ x) (hp : 1 ≤ p) (hc : Nat.repeat T p x = x) :
    p - oddSteps T p x = 2 * oddSteps T p x ∧ p = 3 * oddSteps T p x := by
  have hreg := cycle_regime x p hx hp hc 0
  have hb := walk_balance x hreg p
  have hle := oddSteps_le T p x
  rw [hc] at hb
  omega

theorem TT_odd {x : Nat} (hx : x % 2 = 1) : T (T x) = S x := by
  rw [T_odd hx, T_even (h_even hx), S_odd hx]

theorem T_S_link : ∀ s x, Nat.repeat T (s + oddSteps S s x) x = Nat.repeat S s x ∧
    oddSteps T (s + oddSteps S s x) x = oddSteps S s x := by
  intro s
  induction s with
  | zero => intro x; exact ⟨rfl, rfl⟩
  | succ s ih =>
    intro x
    obtain ⟨ih1, ih2⟩ := ih (S x)
    rw [oddSteps_succ' S s x]
    rcases Nat.mod_two_eq_zero_or_one x with he | ho
    · rw [ite_eq_right (by omega), Nat.zero_add,
        show s + 1 + oddSteps S s (S x) = (s + oddSteps S s (S x)) + 1 by omega,
        repeat_succ', repeat_succ' S, oddSteps_succ', ite_eq_right (by omega), Nat.zero_add,
        T_even he, ← S_even he]
      exact ⟨ih1, ih2⟩
    · rw [ite_eq_left ho,
        show s + 1 + (1 + oddSteps S s (S x)) = (s + oddSteps S s (S x)) + 1 + 1 by omega,
        repeat_succ', repeat_succ', repeat_succ' S, oddSteps_succ', oddSteps_succ',
        ite_eq_left ho, ite_eq_right (by rw [T_odd ho]; have := h_even ho; omega), TT_odd ho]
      exact ⟨ih1, by omega⟩

theorem S_cycle_even (x s : Nat) (hx : 1 ≤ x) (hs : 1 ≤ s) (hc : Nat.repeat S s x = x) :
    s = 2 * oddSteps S s x := by
  obtain ⟨l1, l2⟩ := T_S_link s x
  rw [hc] at l1
  have := (cycle_balance x (s + oddSteps S s x) hx (by omega) l1).2
  rw [l2] at this
  omega

end XorCollatz
