# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact-integer computation and verification script for XOR Collatz. | Sections 2, 3, 4, 7 | 1 s |
| `paper/figures/make_drift.py` | Generate Figure 2: Two-phase drift comparing XOR Collatz vs classical Collatz. | not named in the text | 1 s |
| `paper/figures/make_hero.py` | Generate Page-1 wide-banner Hero Graphic for `xor-collatz` (Draft 1). | not named in the text | 1 s |
| `paper/figures/make_step_anatomy.py` | Generate Figure 2: Bit-by-bit carry XOR step (n = 3, 5, 25) and alternating climb grid. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |
| `paper/verify_external_logs.py` | Fail-closed verifier for archived external sweep, L <= 24 cycle, and stress logs. | Sections 4, 7 | not run for this page |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| (Section 4 secondary): (1) Standalone Python sweep through 2^18 = 262,144 and four-start 2,048-bit drift (+0.0006 at q = 0.3337 then -0.4050 at q = 0.1983 vs classical -0.1334 / -0.1373); (2) by the archived logs of C sweeps, every 1 <= n < 2^36 = 68,719,476,736 enters 3 -> 12 -> 6 -> 3 (split at 2^35; the sweeps follow each odd n >= 5 until its orbit first falls below n); and (3) by the archived logs of the exact 2-adic enumeration, no other positive shortcut cycle has length L <= 24 (plain period p <= 36), plus archived stress and drift logs | The full claim relies on a certificate. Computation outside Lean, not in the counts of main results or abstract claims. The bounds n < 2^35, n < 2^36 and L <= 24 rest on the archived logs in data/ and on the C programs that wrote them, which are not in this folder. The two Python scripts do not repeat those runs. They check that the logged intervals and shards leave no gap, the exit records, the recorded extremal orbits, the necklace counts, and the reported integer and undecided totals. Their own complete runs, both in compute.py, go only to n <= 2^18 = 262,144 and to cycles of length L <= 12. The first sweep skipped the starts below 4 and the even starts; 1, 2 and 3 are checked directly. | `paper/compute.py` (Own complete runs in exact integers: every start through 2^18 and every shortcut cycle of length L <= 12; also the four-start 2,048-bit drift and the generated tables. For the larger bounds it only checks the archived logs in data/: intervals, exit records, recorded extremal orbits, counts and reported totals.)<br>`paper/verify_external_logs.py`, not run for this page; `verify_external_logs.out` is what it printed in an earlier run (Checks the archived logs behind Proposition 8(2) and 8(3) and does not repeat their runs: intervals and shards without a gap, exit records, replay of the recorded extremal orbits, necklace counts by Burnside, and reported integer and undecided totals.) |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
These records are from earlier runs that were not repeated for this page: `data/dossier/drift.out`, `data/dossier/sweep.out`, `verify_external_logs.out`.
The Python import scan found matplotlib, numpy.

A folder that the paper names is here inside `paper/`: `data/` is `paper/data/`.

These files belong to the edition 2026-12-28-v6 of the paper.

## Checksums

`SHA256SUMS` covers the files that were laid into this folder and its subfolders for the paper, except this `README.md` and `SHA256SUMS` itself. A file here that it does not list comes with the Lean package. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `52567e4efe1828d4919f30ce6a7353655f18dbc152cf099c3e64b0a545762b7f`; of this copy: `714d2eca5b4b9b2c811e23cb2b82b87a41628d7175fcead18bca602a56a494a8`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and where no path is given the output goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
