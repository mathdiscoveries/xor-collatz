# XOR Collatz: Structural Companion Theorems, Two-Phase Carry Drift, and Computational Evidence Below $2^{36}$

Pure-kernel Lean 4.35 + Mathlib formalization covering **all 6 of 6 proved main results (100%)** and **all 6 of 6 proved abstract claims (100%)** with **zero external certificates** (`150` compared theorems in `Challenge.lean` / `Solution.lean`; `278/278` axiom-audited public declarations in the companion verification archive at mathdiscoveries.org, zero `sorry` in `Solution.lean`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only). Conjecture 7 (global convergence of every positive integer to `3 -> 12 -> 6 -> 3`, absence of cycles beyond `L = 24` shortcut steps, and origin of the phase-2 carry-written parity bias) remains explicitly open.

- **Companion preprint, interactive Lean 4 Proof Blueprint, and verification archive:** https://mathdiscoveries.org/results/xor-collatz
- **Author:** Tyler B. Hughes (AI-assisted mathematical research and formalization; unrefereed)

## Highlights

- **Carry Identity & Fair-Parity Bijection (`h_carry_identity`, `h_lower_bound_v2`, `h_bounds`, `parityVec_bijective_zmod`, `theorem1_parity_and_carry`, `paper_thm1_parity_and_carry`):** For odd $n \ge 1$, $h(n) = (3n + 1) \oplus 2n = (n + 1) + 2(2n \mathbin{\&} \neg(3n + 1))$ is even with $h(n) \ge (n + 1) + 2^{v_2(n + 1) + 1}$ and $n + 5 \le h(n) \le 5n + 1$; for every $k \ge 1$, the opening $k$ shortcut parities depend only on $n \bmod 2^k$ and biject $\mathbb{Z}/2^k\mathbb{Z} \to \{0, 1\}^k$.
- **The 11-Regime & Exact Bit-Length Walk (`in11Regime_iff_top_bits`, `in11Regime_T`, `universal_entry_11Regime`, `bitLen_walk_drift_rat`, `fair_coin_drift_zero`, `cycle_even_eq_two_odd`, `shortcutCycle_balanced`, `paper_thm2_walk_11_regime`):** Leading binary digits `11` are invariant under $T$ and $S$, entered within at most $2\ell(n) - 1$ steps by every $n \ge 1$, with exact $+2 / -1$ bit-length steps, zero fair-coin drift at $q = 1/3$, and exact $2:1$ halving-to-odd ratio ($p = 3O$, even balanced shortcut length $2O$) on every cycle.
- **Mersenne Collapse (`h_mersenne`, `mersenne_orbit_before_three`, `mersenne_reaches_three`, `paper_prop3_mersenne_collapse`):** For every $m \ge 1$, $h(2^m - 1) = 3 \cdot 2^m$ and $2^m - 1$ reaches $3$ in exactly $m + 1$ plain steps with no earlier visit to $3$.
- **Alternating Starts & Base-16 $\mathbb{F}_2[x]$ Dynamics (`tail_strip`, `g_h_Phi`, `alternating_at_4k`, `alternating_two_pow_strict_peak_and_first_hit`, `alternating_peak_ratio_eq`, `alternating_peak_ratio_tendsto`, `alternating_j0_exception`, `paper_thm4_alternating`):** For $A_k = (4^k - 1)/3$, $T^{4k}(A_k) = S^{2k}(A_k) = 6\,D_k(16)$ encodes $P \mapsto (x + 1)P + 1$ over $\mathbb{F}_2[x]$; for $k = 2^j$ ($j \ge 1$), the strict global peak $3 \cdot 2^{4k - 2}$ at step $4k - 1$ satisfies $\text{peak}/A_k^2 \to 27/4 = 6.75$ and first hits $3$ at step $8k - 3$ (sole exception $j = 0$: $1 \to 6 \to 3$).
- **Swapped-Order Companion (`swapped_odd_bitLen_nonincreasing`, `swapped_strict_bitLen_drop`, `swapped_reaches_one_or_three`, `swapped_cycle_classification`, `paper_thm5_swapped`):** Under $\widetilde{T}(n) = (n \oplus 2n) + 1$ (odd), $n/2$ (even), odd bit lengths never increase and every $n \ge 1$ enters $1 \to 4 \to 2 \to 1$ or $3 \to 6 \to 3$.
- **Pure-Kernel Short-Cycle Exclusion, Local Sweep & Worked Checks (`no_nontrivial_shortcut_cycle_le_12`, `no_nontrivial_cycle_le_18`, `all_reach_three_le_10000`, `orbit5_summary`, `benchmark_179477`, `benchmark_87381`, `benchmark_764837`, `mutation1..4`, `paper_prop6_kernel_verification`):** Verified $2$-adic column-automaton exclusion of all nontrivial cycles of length $L \le 12$ shortcut steps ($p \le 18$ plain steps) of arbitrary element magnitude, exhaustive convergence of all $1 \le n \le 10{,}000$, worked orbits, benchmark checkpoints, and all four negative-mutation controls.

## Verification

```sh
lake build Challenge Solution
```

Conjecture 7 (every $n \ge 1$ reaches $3 \to 12 \to 6 \to 3$) remains open. No human mathematician has yet refereed the proof.

## Prior Work and Antecedents

- *"[OEIS A245471](https://oeis.org/A245471), the carry-less member."* ([OEIS A245471](https://oeis.org/A245471), the carry-less member.).
- *"Hicks, Mullen, Yucas and Zavislak, on a polynomial analogue of the"* (Hicks, Mullen, Yucas and Zavislak, on a polynomial analogue of the).
