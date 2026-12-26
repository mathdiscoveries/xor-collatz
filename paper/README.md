# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact-integer computation and verification script for XOR Collatz. | Sections 2, 3, 4, 7 | 1 s |
| `paper/figures/make_drift.py` | Generate Figure 2: Two-phase drift comparing XOR Collatz vs classical Collatz. | not named in the text | 2 s |
| `paper/figures/make_hero.py` | Generate Page-1 wide-banner Hero Graphic for `xor-collatz` (Draft 1). | not named in the text | 1 s |
| `paper/figures/make_step_anatomy.py` | Generate Figure 2: Bit-by-bit carry XOR step (n = 3, 5, 25) and alternating climb grid. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |
| `paper/verify_external_logs.py` | Fail-closed verifier for archived external sweep, L <= 24 cycle, and stress logs. | Sections 4, 7 | not run for this page |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| (Section 4 secondary): (1) Standalone Python sweep through 2^18 = 262,144 and four-start 2,048-bit drift (+0.0006 at q = 0.3337 then -0.4050 at q = 0.1983 vs classical -0.1334 / -0.1373); (2) archived multi-program C sweeps verifying all 1 <= n < 2^36 = 68,719,476,736 (split at 2^35); and (3) exact 2-adic exclusion of all other positive shortcut cycles of length L <= 24 (plain periods p <= 36) plus archived stress and drift logs | by the program, not in Lean | `paper/compute.py`, `paper/verify_external_logs.py`, not run for this page; `verify_external_logs.out` is what it printed in an earlier run |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte, but for the lines shown below. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
These records are from earlier runs that were not repeated for this page: `data/dossier/drift.out`, `data/dossier/sweep.out`, `verify_external_logs.out`.
They need Python 3 and matplotlib, numpy.

`compute.out` is the file recorded for the paper. A new run gives 1 of its lines in other words, with the same numbers and verdicts:

    line 1, recorded:  XOR Collatz Draft 3 compute.py: 73 values, 2 tables, 38 checks
    line 1, new run:   XOR Collatz compute.py: 73 values, 2 tables, 38 checks

A folder that the paper names is here inside `paper/`: `data/` is `paper/data/`.

These files belong to the edition 2026-12-17-v5 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `c842631ac1b476c942f67cf694ca4df7df108e0903b31c8f1504da958421a9f7`; of this copy: `2a6644a0e74a7bb9411f48df92347b577f1ec82667f26baddb900283fde72486`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
