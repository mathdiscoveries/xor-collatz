/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XorCollatz.Basic

/-!
# Theorem 1: Carry Identity and Fair-Parity Bijection

* `h_carry`: `h(n) = (n + 1) + 2 (2n & ¬(3n + 1))` for every `n`;
* `h_even`, `h_ge`, `h_le`: for odd `n`, `h(n)` is even and `n + 5 ≤ h(n) ≤ 5n + 1`;
* `h_flip`: adding `2^j` (`j ≥ 1`) to `n` adds `2^j` to `h(n)` modulo `2^(j+1)`;
* `parity_congr`, `parity_inj`, `parity_surj`: the shortcut parity vector `P_k(n)`
  depends only on `n mod 2^k` and is a bijection `ℤ/2^kℤ → {0, 1}^k`.
-/

@[expose] public section

namespace XorCollatz

/-! ### Unfolding the maps -/

theorem h_def (n : Nat) : h n = (3 * n + 1) ^^^ (2 * n) := rfl

theorem T_odd {n : Nat} (hn : n % 2 = 1) : T n = h n := by
  unfold T; rw [ite_eq_right (by omega)]

theorem T_even {n : Nat} (hn : n % 2 = 0) : T n = n / 2 := by
  unfold T; rw [ite_eq_left hn]

theorem S_odd {n : Nat} (hn : n % 2 = 1) : S n = h n / 2 := by
  unfold S; rw [ite_eq_right (by omega)]

theorem S_even {n : Nat} (hn : n % 2 = 0) : S n = n / 2 := by
  unfold S; rw [ite_eq_left hn]

theorem Tswap_odd {n : Nat} (hn : n % 2 = 1) : Tswap n = (n ^^^ (2 * n)) + 1 := by
  unfold Tswap; rw [ite_eq_right (by omega)]

theorem Tswap_even {n : Nat} (hn : n % 2 = 0) : Tswap n = n / 2 := by
  unfold Tswap; rw [ite_eq_left hn]

theorem pow_eq_mul_pow_pred (b r : Nat) (hr : 1 ≤ r) : b ^ r = b * b ^ (r - 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact Nat.pow_succ'

theorem two_le_two_pow {j : Nat} (hj : 1 ≤ j) : 2 ≤ 2 ^ j := by
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) hj
  rw [Nat.pow_one] at this
  exact this

/-! ### Carry identity and bounds -/

theorem h_even {n : Nat} (hn : n % 2 = 1) : h n % 2 = 0 := by
  rw [h_def, xor_mod_two]; omega

theorem h_carry (n : Nat) : h n = (n + 1) + 2 * andNot (2 * n) (3 * n + 1) := by
  have := xor_add_eq (3 * n + 1) (2 * n)
  rw [h_def]; omega

theorem h_le (n : Nat) : h n ≤ 5 * n + 1 := by
  have := andNot_le (2 * n) (3 * n + 1)
  rw [h_carry]; omega

theorem exists_two_pow_mul_odd_aux :
    ∀ N m : Nat, m ≤ N → 1 ≤ m → ∃ v q : Nat, m = 2 ^ v * (2 * q + 1) := by
  intro N
  induction N with
  | zero => intro m h1 h2; omega
  | succ N ih =>
    intro m h1 h2
    by_cases hodd : m % 2 = 1
    · exact ⟨0, m / 2, by rw [Nat.pow_zero, Nat.one_mul]; omega⟩
    · obtain ⟨v, q, hq⟩ := ih (m / 2) (by omega) (by omega)
      exact ⟨v + 1, q, by rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc, ← hq]; omega⟩

theorem exists_two_pow_mul_odd (m : Nat) (hm : 1 ≤ m) :
    ∃ v q : Nat, m = 2 ^ v * (2 * q + 1) :=
  exists_two_pow_mul_odd_aux m m (Nat.le_refl m) hm

theorem h_ge {n : Nat} (hn : n % 2 = 1) : n + 5 ≤ h n := by
  obtain ⟨v, q, hvq⟩ := exists_two_pow_mul_odd (n + 1) (by omega)
  have hv : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with hv0 | hv0
    · rw [hv0, Nat.pow_zero, Nat.one_mul] at hvq; omega
    · exact hv0
  have hM : 2 ≤ 2 ^ v := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hv
    rw [Nat.pow_one] at this
    exact this
  generalize hMdef : 2 ^ v = M at hvq hM
  have hMq : M * (2 * q + 1) = 2 * (M * q) + M := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
  have e1 : 2 * n = M * (4 * q + 1) + (M - 2) := by
    have : M * (4 * q + 1) = 4 * (M * q) + M := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    omega
  have e2 : 3 * n + 1 = M * (6 * q + 2) + (M - 2) := by
    have : M * (6 * q + 2) = 6 * (M * q) + 2 * M := by
      rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm M 2]
    omega
  have hMpos : 0 < M := by omega
  have q1 : 2 * n / M = 4 * q + 1 := by
    rw [e1, Nat.mul_add_div hMpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have q2 : (3 * n + 1) / M = 6 * q + 2 := by
    rw [e2, Nat.mul_add_div hMpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have t1 : (2 * n).testBit v = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, hMdef, q1]
    exact decide_eq_true (by omega)
  have t2 : (3 * n + 1).testBit v = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq, hMdef, q2]
    exact decide_eq_false (by omega)
  have t3 : (andNot (2 * n) (3 * n + 1)).testBit v = true := by
    simp [testBit_andNot, t1, t2]
  have hge := Nat.ge_two_pow_of_testBit t3
  rw [hMdef] at hge
  rw [h_carry]; omega

/-! ### Residues modulo powers of two -/

theorem lin_mod (a b M n m : Nat) (hnm : n % M = m % M) :
    (a * n + b) % M = (a * m + b) % M := by
  have hn := Nat.div_add_mod n M
  have hm := Nat.div_add_mod m M
  have e1 : a * n + b = (a * (n % M) + b) + M * (a * (n / M)) := by
    conv => lhs; rw [← hn]
    rw [Nat.mul_add, Nat.mul_left_comm]; omega
  have e2 : a * m + b = (a * (m % M) + b) + M * (a * (m / M)) := by
    conv => lhs; rw [← hm]
    rw [Nat.mul_add, Nat.mul_left_comm]; omega
  rw [e1, e2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, hnm]

theorem h_mod (i n m : Nat) (hnm : n % 2 ^ i = m % 2 ^ i) : h n % 2 ^ i = h m % 2 ^ i := by
  rw [h_def, h_def, Nat.xor_mod_two_pow, Nat.xor_mod_two_pow, lin_mod 3 1 _ n m hnm]
  have := lin_mod 2 0 _ n m hnm
  simp only [Nat.add_zero] at this
  rw [this]

theorem mod_two_pow_succ (x j : Nat) :
    x % 2 ^ (j + 1) = x % 2 ^ j + 2 ^ j * (x / 2 ^ j % 2) := by
  rw [Nat.pow_succ, Nat.mod_mul]

theorem flip_top (j x : Nat) (hx : x < 2 ^ (j + 1)) : (x + 2 ^ j) % 2 ^ (j + 1) = x ^^^ 2 ^ j := by
  have hW : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpos := Nat.two_pow_pos j
  have hx' : x = 2 ^ j * (x / 2 ^ j) + x % 2 ^ j := (Nat.div_add_mod x _).symm
  have hlt := Nat.mod_lt x hpos
  have hq : x / 2 ^ j < 2 := by
    rw [Nat.div_lt_iff_lt_mul hpos]; omega
  have hxor : x ^^^ 2 ^ j = 2 ^ j * (x / 2 ^ j ^^^ 1) + x % 2 ^ j := by
    have := xor_block j (x / 2 ^ j) (x % 2 ^ j) 1 0 hlt hpos
    rw [← hx', Nat.mul_one, Nat.add_zero, Nat.xor_zero] at this
    exact this
  rw [hxor, hW]
  -- `omega` records no sign facts for `x / 2 ^ j` (non-literal divisor), so name the
  -- quotient, remainder and power as plain variables first.
  generalize x / 2 ^ j = q at hx' hq ⊢
  generalize x % 2 ^ j = r at hx' hlt ⊢
  generalize 2 ^ j = P at hx' hlt hpos ⊢
  rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
  · rw [show (0 : Nat) ^^^ 1 = 1 by decide, Nat.mul_one, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show (1 : Nat) ^^^ 1 = 0 by decide, Nat.mul_zero, Nat.zero_add,
      show x + P = r + 2 * P * 1 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]

theorem add_half_mod_ne (j x : Nat) : (x + 2 ^ j) % 2 ^ (j + 1) ≠ x % 2 ^ (j + 1) := by
  have hW : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpos := Nat.two_pow_pos j
  rw [hW]
  have hy := Nat.mod_lt x (show 0 < 2 * 2 ^ j by omega)
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 2 ^ j < 2 * 2 ^ j by omega)]
  revert hy
  generalize x % (2 * 2 ^ j) = y
  intro hy
  by_cases hc : y + 2 ^ j < 2 * 2 ^ j
  · rw [Nat.mod_eq_of_lt hc]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem xor_right_comm' (a b c : Nat) : (a ^^^ b) ^^^ c = (a ^^^ c) ^^^ b := by
  rw [Nat.xor_assoc a b c, Nat.xor_comm b c, ← Nat.xor_assoc a c b]

/-- Bit flip: for `j ≥ 1`, `h(n + 2^j) ≡ h(n) + 2^j (mod 2^(j+1))`. -/
theorem h_flip (j n : Nat) (_hj : 1 ≤ j) :
    h (n + 2 ^ j) % 2 ^ (j + 1) = (h n + 2 ^ j) % 2 ^ (j + 1) := by
  have hW : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  have ha : (3 * (n + 2 ^ j) + 1) % 2 ^ (j + 1) =
      ((3 * n + 1) % 2 ^ (j + 1) + 2 ^ j) % 2 ^ (j + 1) := by
    rw [show 3 * (n + 2 ^ j) + 1 = (3 * n + 1 + 2 ^ j) + 2 ^ (j + 1) * 1 by rw [hW]; omega,
      Nat.add_mul_mod_self_left, Nat.mod_add_mod]
  have hb : (2 * (n + 2 ^ j)) % 2 ^ (j + 1) = (2 * n) % 2 ^ (j + 1) := by
    rw [show 2 * (n + 2 ^ j) = 2 * n + 2 ^ (j + 1) * 1 by rw [hW]; omega,
      Nat.add_mul_mod_self_left]
  have hlt := Nat.mod_lt (3 * n + 1) (Nat.two_pow_pos (j + 1))
  have hlt' := Nat.mod_lt (h n) (Nat.two_pow_pos (j + 1))
  have hr : (h n + 2 ^ j) % 2 ^ (j + 1) =
      ((3 * n + 1) % 2 ^ (j + 1) ^^^ (2 * n) % 2 ^ (j + 1)) ^^^ 2 ^ j := by
    rw [← Nat.mod_add_mod (h n) (2 ^ (j + 1)) (2 ^ j), flip_top j _ hlt', h_def,
      Nat.xor_mod_two_pow]
  rw [h_def (n + 2 ^ j), Nat.xor_mod_two_pow, ha, hb, flip_top j _ hlt, hr]
  exact xor_right_comm' _ _ _

/-- `h` is injective modulo `2^j` on odd numbers. -/
theorem h_inj_mod : ∀ j n m, n % 2 = 1 → m % 2 = 1 → h n % 2 ^ j = h m % 2 ^ j →
    n % 2 ^ j = m % 2 ^ j := by
  intro j
  induction j with
  | zero => intro n m _ _ _; simp [Nat.mod_one]
  | succ j ih =>
    intro n m hn hm hnm
    have hdvd : 2 ^ j ∣ 2 ^ (j + 1) := Nat.pow_dvd_pow 2 (Nat.le_succ j)
    have hj : h n % 2 ^ j = h m % 2 ^ j := by
      rw [← Nat.mod_mod_of_dvd (h n) hdvd, hnm, Nat.mod_mod_of_dvd _ hdvd]
    have hlow := ih n m hn hm hj
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0; simp only [Nat.zero_add, Nat.pow_one]; omega
    · rw [mod_two_pow_succ n j, mod_two_pow_succ m j, hlow]
      have en := Nat.mod_lt (n / 2 ^ j) (show 0 < 2 by decide)
      have em := Nat.mod_lt (m / 2 ^ j) (show 0 < 2 by decide)
      by_cases heq : n / 2 ^ j % 2 = m / 2 ^ j % 2
      · rw [heq]
      · exfalso
        -- the residues of `n` and `m` modulo `2^(j+1)` differ by exactly `2^j`
        have key : ∀ x y : Nat, x % 2 = 1 → x % 2 ^ j = y % 2 ^ j →
            x / 2 ^ j % 2 = 0 → y / 2 ^ j % 2 = 1 → h x % 2 ^ (j + 1) ≠ h y % 2 ^ (j + 1) := by
          intro x y hx hxy hx0 hy1 hcontra
          have hxr : x % 2 ^ (j + 1) = x % 2 ^ j := by
            rw [mod_two_pow_succ, hx0, Nat.mul_zero, Nat.add_zero]
          have hyr : y % 2 ^ (j + 1) = x % 2 ^ j + 2 ^ j := by
            rw [mod_two_pow_succ, hy1, hxy, Nat.mul_one]
          have hW : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
          have hrlt : x % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
          have hr1 : x % 2 ^ j % 2 ^ (j + 1) = x % 2 ^ j := Nat.mod_eq_of_lt (by omega)
          have hrr : (x % 2 ^ j + 2 ^ j) % 2 ^ (j + 1) = x % 2 ^ j + 2 ^ j :=
            Nat.mod_eq_of_lt (by omega)
          have e1 : h x % 2 ^ (j + 1) = h (x % 2 ^ j) % 2 ^ (j + 1) :=
            h_mod _ _ _ (by rw [hxr, hr1])
          have e2 : h y % 2 ^ (j + 1) = h (x % 2 ^ j + 2 ^ j) % 2 ^ (j + 1) :=
            h_mod _ _ _ (by rw [hyr, hrr])
          rw [e1, e2, h_flip j _ hj1] at hcontra
          exact add_half_mod_ne j (h (x % 2 ^ j)) hcontra.symm
        rcases (show n / 2 ^ j % 2 = 0 ∨ n / 2 ^ j % 2 = 1 by omega) with h0 | h1
        · exact key n m hn hlow h0 (by omega) hnm
        · exact key m n hm hlow.symm (by omega) h1 hnm.symm

/-- Adding `2^j` flips bit `j` and keeps the lower bits. -/
theorem add_two_pow_mod (j x y : Nat) (hxy : x % 2 ^ j = y % 2 ^ j)
    (hb : x / 2 ^ j % 2 ≠ y / 2 ^ j % 2) : (x + 2 ^ j) % 2 ^ (j + 1) = y % 2 ^ (j + 1) := by
  have hpos := Nat.two_pow_pos j
  have e1 : (x + 2 ^ j) % 2 ^ j = x % 2 ^ j := Nat.add_mod_right x (2 ^ j)
  have e2 : (x + 2 ^ j) / 2 ^ j = x / 2 ^ j + 1 := Nat.add_div_right x hpos
  have e3 : (x / 2 ^ j + 1) % 2 = y / 2 ^ j % 2 := by omega
  rw [mod_two_pow_succ (x + 2 ^ j) j, mod_two_pow_succ y j, e1, e2, e3, hxy]

/-- `h` maps the odd residues modulo `2^j` onto the even residues modulo `2^j`. -/
theorem h_surj_mod : ∀ j, 1 ≤ j → ∀ t, t % 2 = 0 →
    ∃ n, n % 2 = 1 ∧ n < 2 ^ j ∧ h n % 2 ^ j = t % 2 ^ j := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    intro t ht
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      have h1 : h 1 = 6 := by decide
      refine ⟨1, rfl, by decide, ?_⟩
      rw [h1, Nat.zero_add, Nat.pow_one]
      omega
    · obtain ⟨n, hn, hnlt, hnt⟩ := ih hj1 t ht
      have hW : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
      by_cases heq : h n / 2 ^ j % 2 = t / 2 ^ j % 2
      · exact ⟨n, hn, by omega,
          by rw [mod_two_pow_succ (h n) j, mod_two_pow_succ t j, hnt, heq]⟩
      · refine ⟨n + 2 ^ j, ?_, by omega, ?_⟩
        · have : 2 ^ j % 2 = 0 := Nat.two_pow_mod_two_eq_zero.2 hj1
          omega
        · rw [h_flip j n hj1]
          exact add_two_pow_mod j (h n) t hnt heq

/-! ### The shortcut map modulo powers of two -/

theorem div_two_mod (x k : Nat) : x / 2 % 2 ^ k = x % 2 ^ (k + 1) / 2 := by
  rw [Nat.pow_succ', Nat.mod_mul_right_div_self]

theorem S_mod (k n m : Nat) (hnm : n % 2 ^ (k + 1) = m % 2 ^ (k + 1)) :
    S n % 2 ^ k = S m % 2 ^ k := by
  have hdvd : 2 ∣ 2 ^ (k + 1) := ⟨2 ^ k, Nat.pow_succ'⟩
  have hp : n % 2 = m % 2 := by
    rw [← Nat.mod_mod_of_dvd n hdvd, hnm, Nat.mod_mod_of_dvd _ hdvd]
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · rw [S_even h0, S_even (by omega), div_two_mod, div_two_mod, hnm]
  · rw [S_odd h1, S_odd (by omega), div_two_mod, div_two_mod, h_mod _ _ _ hnm]

theorem mod_of_half (k x y : Nat) (hx : x % 2 = 0) (hy : y % 2 = 0)
    (hxy : x / 2 % 2 ^ k = y / 2 % 2 ^ k) : x % 2 ^ (k + 1) = y % 2 ^ (k + 1) := by
  have ex : x = 2 * (x / 2) := by omega
  have ey : y = 2 * (y / 2) := by omega
  rw [ex, ey, Nat.pow_succ', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hxy]

theorem S_inj_step (k n m : Nat) (hp : n % 2 = m % 2) (hnm : S n % 2 ^ k = S m % 2 ^ k) :
    n % 2 ^ (k + 1) = m % 2 ^ (k + 1) := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · rw [S_even h0, S_even (by omega)] at hnm
    exact mod_of_half k n m h0 (by omega) hnm
  · rw [S_odd h1, S_odd (by omega)] at hnm
    have := mod_of_half k (h n) (h m) (h_even h1) (h_even (by omega)) hnm
    exact h_inj_mod (k + 1) n m h1 (by omega) this

theorem S_surj_step (k b r : Nat) (hb : b < 2) :
    ∃ n, n < 2 ^ (k + 1) ∧ n % 2 = b ∧ S n % 2 ^ k = r % 2 ^ k := by
  have hpos := Nat.two_pow_pos k
  have hW : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · have hr := Nat.mod_lt r hpos
    refine ⟨2 * (r % 2 ^ k), by omega, by omega, ?_⟩
    rw [S_even (by omega), show 2 * (r % 2 ^ k) / 2 = r % 2 ^ k by omega, Nat.mod_mod]
  · obtain ⟨n, hn, hnlt, hnt⟩ := h_surj_mod (k + 1) (by omega) (2 * r) (by omega)
    refine ⟨n, hnlt, hn, ?_⟩
    rw [S_odd hn, div_two_mod, hnt, hW, Nat.mul_mod_mul_left]
    omega

/-! ### Parity vectors -/

theorem parityVec_zero_val (k n : Nat) (i : Fin (k + 1)) (hi : i.val = 0) :
    (parityVec (k + 1) n i).val = n % 2 := by
  obtain ⟨v, hv⟩ := i
  cases v with
  | zero => rfl
  | succ v => exact absurd hi (Nat.succ_ne_zero v)

theorem parityVec_succ_val (k n i : Nat) (hi : i + 1 < k + 1) :
    parityVec (k + 1) n ⟨i + 1, hi⟩ = parityVec k (S n) ⟨i, by omega⟩ := by
  apply Fin.ext
  show Nat.repeat S (i + 1) n % 2 = Nat.repeat S i (S n) % 2
  rw [repeat_succ']

theorem parity_congr : ∀ k n m, n % 2 ^ k = m % 2 ^ k → parityVec k n = parityVec k m := by
  intro k
  induction k with
  | zero => intro n m _; funext i; exact i.elim0
  | succ k ih =>
    intro n m hnm
    funext x
    obtain ⟨i, hi⟩ := x
    rcases i with _ | i
    · apply Fin.ext
      rw [parityVec_zero_val k n ⟨0, hi⟩ rfl, parityVec_zero_val k m ⟨0, hi⟩ rfl]
      have hdvd : 2 ∣ 2 ^ (k + 1) := ⟨2 ^ k, Nat.pow_succ'⟩
      rw [← Nat.mod_mod_of_dvd n hdvd, hnm, Nat.mod_mod_of_dvd _ hdvd]
    · rw [parityVec_succ_val, parityVec_succ_val, ih (S n) (S m) (S_mod k n m hnm)]

theorem parity_inj : ∀ k n m, parityVec k n = parityVec k m → n % 2 ^ k = m % 2 ^ k := by
  intro k
  induction k with
  | zero => intro n m _; simp [Nat.mod_one]
  | succ k ih =>
    intro n m hnm
    have h0 : n % 2 = m % 2 := by
      rw [← parityVec_zero_val k n ⟨0, by omega⟩ rfl, ← parityVec_zero_val k m ⟨0, by omega⟩ rfl,
        hnm]
    have hS : parityVec k (S n) = parityVec k (S m) := by
      funext x
      obtain ⟨i, hi⟩ := x
      rw [← parityVec_succ_val k n i (by omega), ← parityVec_succ_val k m i (by omega), hnm]
    exact S_inj_step k n m h0 (ih _ _ hS)

theorem parity_surj : ∀ k (v : Fin k → Fin 2), ∃ n, n < 2 ^ k ∧ parityVec k n = v := by
  intro k
  induction k with
  | zero => intro v; exact ⟨0, by decide, funext fun i => i.elim0⟩
  | succ k ih =>
    intro v
    obtain ⟨r, hr, hrv⟩ := ih (fun i => v i.succ)
    obtain ⟨n, hnlt, hn2, hnS⟩ :=
      S_surj_step k (v ⟨0, Nat.succ_pos k⟩).val r (v ⟨0, Nat.succ_pos k⟩).isLt
    refine ⟨n, hnlt, ?_⟩
    funext x
    obtain ⟨i, hi⟩ := x
    rcases i with _ | i
    · apply Fin.ext
      rw [parityVec_zero_val k n ⟨0, hi⟩ rfl, hn2]
      all_goals rfl
    · rw [parityVec_succ_val, parity_congr k (S n) r hnS, hrv]
      all_goals rfl

end XorCollatz
