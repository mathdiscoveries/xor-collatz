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
- **K. Hicks, G. L. Mullen, J. L. Yucas, and R. Zavislak**, *"A polynomial analogue of the 3n + 1 problem"* (`doi:10.1080/00029890.2008.11920572`, *The American Mathematical Monthly* 115(7), 2008, 615–622) — Full text not read; consulted only via Lagarias's annotated bibliographies (items 35, 107) and secondary summaries. Introduces the polynomial Collatz map over $\mathbb{F}_2[x]$ with odd branch $P \mapsto (x + 1)P + 1$ ($P(0) = 1$) and even branch $P/x$ ($P(0) = 0$); Theorem 4 (`paper_thm4_alternating`) intertwines that odd branch with the auxiliary map $g \circ h$ (where $g(b) = ((3b + 2) \oplus 2b) \oplus 1$), not with the plain map $T$ directly, via the base-16 map $\Phi(P) = 6 \cdot \mathrm{eval}_{16}(P)$ (evaluating $0/1$ coefficients in $\mathbb{N}$), giving $g(h(\Phi(P))) = \Phi((x + 1)P + 1)$ unconditionally on all $P \in \mathbb{F}_2[x]$ (sharing only the odd branch). In the proof of the $A_k$ climb (`XorCollatz.tail_strip`), $g \circ h$ updates the high part $a$ of a padded alternating start $a \cdot 4^r + A_r$ ($a \ge 0$, $r \ge 1$) to $g(h(a))$ when four plain steps remove one base-4 tail digit, so that the whole fourth iterate is $g(h(a)) \cdot 4^{r - 1} + A_{r - 1}$. Theorem 4's contribution is this base-16 embedding into $g \circ h$ and the resulting $A_k$ climb and peak bounds, not the polynomial map itself.
- **Luis H. Gallardo and Olivier Rahavandrainy**, *"On Collatz Conjecture for binary polynomials"* (`https://arxiv.org/abs/2308.01181`, 2023) — Abstract read only; full text not read. Neighbouring Collatz variant for polynomials over $\mathbb{F}_2$, distinct from the integer XOR map.
- **Gil Alon, Angelot Behajaina, and Elad Paran**, *"On the stopping time of the Collatz map in F_2[x]"* (`https://arxiv.org/abs/2401.03210`, 2024) — Abstract read only; full text not read. Bounds stopping times for the Collatz map in $\mathbb{F}_2[x]$ by $O(\deg(f)^{1.5})$, distinct from the integer XOR map.
- **Luis H. Gallardo and Olivier Rahavandrainy**, *"A variant of Collatz's Conjecture over Binary Polynomials"* (`https://arxiv.org/abs/2510.07530`, 2025) — Abstract read only; full text not read. Neighbouring Collatz analogue over $\mathbb{F}_2[x]$; abstract names no integer XOR map.
- **K. R. Matthews and G. M. Leigh**, *"A generalization of the Syracuse algorithm in $\mathbb{F}_q[x]$"* (`doi:10.1016/0022-314X(87)90032-1`, *Journal of Number Theory* 25(3), 1987, 274–278) — Full text not read; consulted only via Lagarias's annotated bibliography (Part I, item 122) and secondary summaries. Background on generalized Syracuse maps over $\mathbb{F}_q[x]$.
- **Riho Terras**, *"A stopping time problem on the positive integers"* (`doi:10.4064/aa-30-3-241-252`, *Acta Arithmetica* 30(3), 1976, 241–252) — Full text not read; consulted via Lagarias's annotated bibliography and secondary summaries. Classical parity-vector equidistribution theorem for $3n + 1$ providing context for Theorem 1.
- Daniel Nichols, "Analogues of the $3x + 1$ Problem in Polynomial Rings of Characteristic 2" ([arXiv:1610.02545](https://arxiv.org/abs/1610.02545)).
- Angelot Behajaina, Elad Paran, "The Collatz map analogue in polynomial rings and in completions" ([arXiv:2312.00390](https://arxiv.org/abs/2312.00390)).
- Manuel Inselmann, "On the average stopping time of the Collatz map in $\mathbb{F}_2[x]$" ([arXiv:2401.12781](https://arxiv.org/abs/2401.12781)).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
