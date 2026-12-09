# XOR Collatz: Structural Companion Theorems, Two-Phase Carry Drift, and Computational Evidence Below $2^{36}$

Pure-kernel Lean 4.35 + Mathlib formalization of the structural theorems for the XOR Collatz map $T(n) = n/2$ (even $n$), $T(n) = (3n + 1) \oplus 2n$ (odd $n$).

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/xor-collatz
- **Repository:** https://github.com/mathdiscoveries/xor-collatz
- **License:** Apache-2.0
- **Provenance:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Compared Theorems

`Challenge.lean`, `Solution.lean`, and `comparator.json` compare 6 headline theorems (`XorCollatz.paper_thm1_parity_and_carry`, `XorCollatz.paper_thm2_walk_11_regime`, `XorCollatz.paper_prop3_mersenne_collapse`, `XorCollatz.paper_thm4_alternating`, `XorCollatz.paper_thm5_swapped`, `XorCollatz.paper_prop6_kernel_verification`), `Solution.lean` and the active modules imported by `XorCollatz.lean` contain zero `sorry` and zero `native_decide` and use standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only, while `Challenge.lean` holds the 6 intentional `sorry` placeholders of the Palomar Comparator interface; Palomar Comparator checks `Solution.lean` against `Challenge.lean` when the package is replayed after submission. `XorCollatz/VerifyDraft2.lean` runs `#print axioms` on the 278 public theorems and lemmas explicitly listed in that file (definitions such as `XorCollatz.A` and `XorCollatz.g` are not queried there). The legacy sources `XorCollatz/Basic.lean`, `XorCollatz/Parity.lean`, and `XorCollatz/Walk.lean` are not imported by `XorCollatz.lean`, not built by the default targets, and not audited. Conjecture 7 (global convergence of every $n \ge 1$ to $3 \to 12 \to 6 \to 3$) remains open.

## Building Locally

```sh
lake build XorCollatz
```

## Prior Work and Antecedents

- **Jeffrey C. Lagarias**, *"The 3x+1 problem: An annotated bibliography (1963–1999)"* (`https://arxiv.org/abs/math/0309224`) — Full annotated bibliography searched by keyword for prior work on bitwise-XOR and polynomial Collatz analogues.
- **Jeffrey C. Lagarias**, *"The 3x+1 Problem: An Annotated Bibliography, II (2000–2009)"* (`https://arxiv.org/abs/math/0608208`) — Full annotated bibliography searched by keyword for prior work on polynomial $3x+1$ analogues over $\mathbb{F}_2[x]$.
- **OEIS Foundation Inc.**, *"A245471: If n is odd, then a(n) = A065621(n+1). If n is even, then a(n) = n/2"* (`https://oeis.org/A245471`) — OEIS entry recording the nearest carry-less relative in the family $(an + 1) \oplus (a - 1)n$.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `source_sha256` records reader-copy edits, and `dossier_sha256` records Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
