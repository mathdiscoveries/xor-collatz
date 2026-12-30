# XOR Collatz: structural theorems for `n/2` and `(3n + 1) ⊕ 2n`

Here `ℕ` contains `0`, `⊕` is bitwise exclusive or, `&` is bitwise and, and `f^t` is the `t`-th iterate of a map `f`.

## Definitions

- `h(n) = (3n + 1) ⊕ 2n` for `n ∈ ℕ`.
- The plain map `T` sends an even `n` to `n/2` and an odd `n` to `h(n)`.
- The shortcut map `S` sends an even `n` to `n/2` and an odd `n` to `h(n)/2`.
- The swapped-order map `T̃` sends an even `n` to `n/2` and an odd `n` to `(n ⊕ 2n) + 1`.
- `ℓ(n) = ⌊log₂ n⌋ + 1` for `n ≥ 1`, and `ℓ(0) = 0`, is the binary length.
- `b & ¬a` is the number whose bit `i` is `1` exactly when bit `i` of `b` is `1` and bit `i` of `a` is `0`.
- `v₂(m)` is the exponent of `2` in `m ≥ 1`.
- `P_k(n) = (n mod 2, S(n) mod 2, …, S^(k−1)(n) mod 2)` is the shortcut parity vector of length `k`.
- An integer `x ≥ 3` lies in the `11`-regime when `3 · 2^(ℓ(x)−2) ≤ x < 2^ℓ(x)`.
- A plain cycle of period `p ≥ 1` is an `x ≥ 1` with `T^p(x) = x`. A shortcut cycle of period `L ≥ 1` is an `x ≥ 1` with `S^L(x) = x`. The periods need not be minimal.
- `A_k = (4^k − 1)/3`.
- `g(b) = ((3b + 2) ⊕ 2b) ⊕ 1`.
- For `P ∈ 𝔽₂[x]`, `P(16)` is the value at `16` of `P` with its coefficients read as the integers `0` and `1`, and `Φ(P) = 6 · P(16)`.
- `D_0 = 0` and `D_(k+1) = (x + 1) D_k + 1` in `𝔽₂[x]`.

## Theorem 1 (carry identity and fair-parity bijection)

1. For every odd `n ≥ 1`, `h(n)` is even and

   `h(n) = (n + 1) + 2 (2n & ¬(3n + 1)) = (n + 1) + 2 (2n − ((3n + 1) & 2n))`.

   Moreover `h(n) ≥ (n + 1) + 2^(v₂(n+1)+1)` and `n + 5 ≤ h(n) ≤ 5n + 1`.
2. For every `k ≥ 1`, `P_k(n)` depends only on `n mod 2^k`, and the induced map `ℤ/2^k → {0, 1}^k` is a bijection.

## Theorem 2 (the `11`-regime and the bit-length walk)

1. An integer `x` lies in the `11`-regime if and only if `x ≥ 3` and its bits at positions `ℓ(x) − 1` and `ℓ(x) − 2` are both `1`.
2. If `x` lies in the `11`-regime, so does `T(x)`, with `ℓ(T(x)) = ℓ(x) + 2` for odd `x` and `ℓ(T(x)) = ℓ(x) − 1` for even `x`.
3. For every `n ≥ 1` some `t ≤ 2ℓ(n) − 1` has `T^t(n)` in the `11`-regime.
4. Let `x` lie in the `11`-regime, and let the first `N` plain steps from `x` contain `O` odd steps and `E = N − O` halvings. Then `ℓ(T^N(x)) − ℓ(x) = 2O − E`. For `N ≥ 1` and `q = O/N` this equals `(3q − 1) N`, and `3q − 1 = 0` at `q = 1/3`.
5. Every plain cycle `x` of period `p` lies in the `11`-regime. Its `p` steps contain `O ≥ 1` odd steps and `E` halvings with `E = 2O` and `p = 3O`. Some iterate `T^r(x)` with `r < p` is a shortcut cycle of period `2O`.
6. Every shortcut cycle `x` of period `L` lies in the `11`-regime, and exactly half of its `L` shortcut steps start at an odd number.

## Proposition 3 (Mersenne starts)

For every `m ≥ 1`, `h(2^m − 1) = 3 · 2^m`, `T^t(2^m − 1) = 3 · 2^(m+1−t) > 3` for `1 ≤ t ≤ m`, and `T^(m+1)(2^m − 1) = 3`.

## Theorem 4 (alternating starts and `𝔽₂[x]`)

1. For every `k ≥ 1`, `ℓ(A_k) = 2k − 1` and `3 A_k + 1 = 4^k`.
2. For every `k ≥ 0`, `x D_k = (x + 1)^k + 1` in `𝔽₂[x]`.
3. For every `P ∈ 𝔽₂[x]`, `g(h(Φ(P))) = Φ((x + 1) P + 1)`.
4. For every `k ≥ 1` and `0 ≤ s < 2k`, `T^(2s)(A_k)` is odd and `T^(2s+1)(A_k)` is even. Moreover `T^(4k)(A_k) = S^(2k)(A_k) = Φ(D_k) = 6 · D_k(16)`.
5. Let `k = 2^j` with `j ≥ 1`. Then `T^(4k−1)(A_k) = 3 · 2^(4k−2)`, and `T^t(A_k) < 3 · 2^(4k−2)` for every `t ≠ 4k − 1`. Also `T^(8k−3)(A_k) = 3`, and `T^t(A_k) ≠ 3` for every `t < 8k − 3`. The peak satisfies

   `3 · 2^(4k−2) / A_k² = (27/4) / (1 − 2^(−2k))²`,

   and along `k = 2^j` this ratio tends to `27/4` as `j → ∞`.
6. For `j = 0`, `A_1 = 1`, `T(1) = 6` and `T²(1) = 3`, and `T^t(1) ≤ 6` for `t ≤ 2`. Here `2 ≠ 8 · 1 − 3` and `6 ≠ 3 · 2^(4·1−2)`, so the formulas in part 5 do not extend to `k = 1`.

## Theorem 5 (the swapped-order map)

1. For every `n ≥ 1` and `t₁ ≤ t₂` with `T̃^(t₂)(n)` odd, `ℓ(T̃^(t₂)(n)) ≤ ℓ(T̃^(t₁)(n))`.
2. For every `n ≥ 1` some iterate `T̃^t(n)` lies in `{1, 4, 2}` or `{3, 6}`.
3. Every `x ≥ 1` with `T̃^p(x) = x` for some `p ≥ 1` lies in `{1, 4, 2}` or `{3, 6}`.
4. `1 → 4 → 2 → 1` and `3 → 6 → 3` under `T̃`.

## Proposition 6 (short cycles, small starts, examples and controls)

1. Every shortcut cycle of period `L ≤ 12` is `3` or `6`. Every plain cycle of period `p ≤ 18` is `3`, `12` or `6`.
2. For every `1 ≤ n ≤ 10,000` some iterate `T^t(n)` equals `3`.
3. `3 → 12 → 6 → 3` under `T`, so `3` is a plain cycle of period `3` and a shortcut cycle of period `2`.
4. `3 · 25 + 1 = 76`, `2 · 25 = 50`, and `h(5) = 26`, `h(13) = 50`, `h(25) = 126`, `h(63) = 192`.
5. The orbit of `5` is `5, 26, 13, 50, 25, 126, 63, 192, 96, 48, 24, 12, 6, 3`. It first meets `{3, 12, 6}` at step `11` and first equals `3` at step `13`. These `13` steps are `4` odd steps and `9` halvings. `T^t(5) ≤ 192` for every `t`, with `T^7(5) = 192`.
6. `T^17(2^16 − 1) = 3`.
7. Three longer orbits pass through these values:
   - `T^40(179477) = 4231065648`, `T^143(179477) = 12` with `43` odd steps among the first `143`, and `T^145(179477) = 3`;
   - `A_9 = 87381`, `T^74(87381) = 68719476732`, `T^109(87381) = 12` and `T^111(87381) = 3`;
   - `T^38(764837) = 67712054028`, `T^157(764837) = 12` with `47` odd steps among the first `157`, and `T^159(764837) = 3`.
8. Four controls show where a changed rule or a dropped hypothesis fails:
   - without carries the odd step is `((2n) ⊕ (n + 1)) ⊕ 2n = n + 1` for every `n`, which is not `12` at `n = 3` and not `126` at `n = 25`;
   - the start `A_1 = 1` is the exception in Theorem 4, part 6;
   - `9` is not in the `11`-regime, and `h(9) = 14` has the same binary length `4` as `9`, not `4 + 2`;
   - `T̃³(1) = 1`, `T̃²(3) = 3`, and `T̃^t(1) ≠ 3` for every `t`.

## What stays open

Whether every `n ≥ 1` reaches `3` under `T` is an open conjecture, and so is whether `T` has a positive cycle outside `{3, 12, 6}`. The results above settle neither.
