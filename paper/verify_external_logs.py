#!/usr/bin/env python3
"""Fail-closed verifier for archived external sweep, L <= 24 cycle, and stress logs.

It reads the logs and does not repeat the runs behind them. It checks:
  1. Contiguous interval coverage [1, 2^35) (exit 0) and [2^35, 2^36) (8 chunks, EXIT 0)
     with live exact-integer replay of the extremum witnesses (2,908,181,973 and 46,081,332,561).
     The first program skipped starts below 4 and even starts, and followed every odd n >= 5
     until its orbit first fell below n; "all descend" and the maximum 259 are about those n.
     The starts 1 and 3 never fall below themselves: 3 is on the cycle and 1 -> 6 -> 3. They
     are checked here directly, with 2 -> 1. The second program followed every odd n.
  2. Complete 10^6 and 10^8 third-program sweep logs with live replay of 764,837, 98,193,693, and A_14.
  3. Complete L = 1..24 exact 2-adic cycle exclusion logs (all shards, contiguous L=24 hex ranges,
     zero undecided cases, only trivial x0=3 alternating cycles on even L, exact Burnside necklace sums).
  4. All 2,367 cycle-shadow starts (truncation depth 2,048; bit lengths 2..3,072; 383 of length 2,048),
     4,648 special algebraic starts (up to 8,478 bits), 262,144-bit start, 16,384-bit / 4,096-bit
     random drift logs, and 1^9 0 / 1^3 0 post-peak slow-family drift logs.
  5. Consistency with the archived drift.out and sweep.out summary logs (data/dossier/).
"""

from __future__ import annotations

import argparse
import math
import re
import sys
from pathlib import Path


def step(n: int) -> int:
    return (n >> 1) if (n & 1) == 0 else ((3 * n + 1) ^ (2 * n))


def descent_stats(n: int) -> tuple[int, int, int]:
    cur, t, mx = n, 0, n
    while cur >= n:
        cur = step(cur)
        t += 1
        if cur > mx:
            mx = cur
    return t, mx, mx.bit_length()


def first_loop_entry(n: int) -> int:
    cur, t = n, 0
    while cur not in (3, 6, 12):
        cur = step(cur)
        t += 1
    return t


def peak_to_start(n: int) -> float:
    cur, mx = n, n
    while cur != 3:
        cur = step(cur)
        if cur > mx:
            mx = cur
    return mx / n


def euler_phi(m: int) -> int:
    res, x, p = m, m, 2
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            res -= res // p
        p += 1
    if x > 1:
        res -= res // x
    return res


def nonzero_necklaces(L: int) -> int:
    total = sum(euler_phi(L // d) * (1 << d) for d in range(1, L + 1) if L % d == 0)
    assert total % L == 0
    return total // L - 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Audit archived XOR Collatz external compute records.")
    parser.add_argument("-d", "--data-dir", default=None, help="Directory holding archived .txt files.")
    parser.add_argument("-D", "--dossier-dir", default=None, help="Directory holding archived dossier files.")
    args = parser.parse_args(argv)

    here = Path(__file__).resolve().parent
    data_dir = Path(args.data_dir) if args.data_dir else (here / "data")
    dossier = Path(args.dossier_dir) if args.dossier_dir else (data_dir / "dossier")

    # 1. [1, 2^35) contiguous chunks (total line-by-line state machine binding each exit line to its own chunk)
    lines_35 = [ln.strip() for ln in (data_dir / "sweep_a3_2e35.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    cur, md35, mn35, chunks_seen, idx35 = 1, 0, 0, 0, 0
    while idx35 < len(lines_35) and lines_35[idx35] != "ALL DONE":
        if lines_35[idx35].startswith("--- restart ") and chunks_seen == 1:
            idx35 += 1
            continue
        assert idx35 + 4 < len(lines_35), "below-2^35 truncated chunk block"
        m_ch = re.fullmatch(
            r"a=3 range \[(\d+),(\d+)\) all descend; max descent time (\d+) at n=(\d+); "
            r"max peak/n ([0-9.e+-]+) at n=(\d+); max peak (\d+) at n=(\d+)",
            lines_35[idx35],
        )
        assert m_ch, f"below-2^35 unexpected line: {lines_35[idx35]}"
        assert re.fullmatch(r"real [0-9.]+", lines_35[idx35 + 1]), f"bad real line: {lines_35[idx35 + 1]}"
        assert re.fullmatch(r"user [0-9.]+", lines_35[idx35 + 2]), f"bad user line: {lines_35[idx35 + 2]}"
        assert re.fullmatch(r"sys [0-9.]+", lines_35[idx35 + 3]), f"bad sys line: {lines_35[idx35 + 3]}"
        lo, hi = int(m_ch.group(1)), int(m_ch.group(2))
        d_val, d_n = int(m_ch.group(3)), int(m_ch.group(4))
        r_s, r_n = m_ch.group(5), int(m_ch.group(6))
        pk_val, p_n = int(m_ch.group(7)), int(m_ch.group(8))
        expected_exit = "chunk 0 exit 0" if chunks_seen == 0 else f"chunk [{lo},{hi}) exit 0"
        assert lines_35[idx35 + 4] == expected_exit, f"below-2^35 exit mismatch: got {lines_35[idx35 + 4]!r}, expected {expected_exit!r}"
        assert hi > lo, f"below-2^35 non-advancing chunk [{lo},{hi})"
        assert lo == cur, f"below-2^35 gap at {cur} != {lo}"
        assert lo <= d_n < hi, f"below-2^35 descent witness {d_n} outside [{lo},{hi})"
        assert lo <= r_n < hi and lo <= p_n < hi, f"below-2^35 peak witness outside [{lo},{hi})"
        td, _, _ = descent_stats(d_n)
        _, rmx, _ = descent_stats(r_n)
        _, pmx, _ = descent_stats(p_n)
        assert td == d_val, f"below-2^35 descent mismatch at {d_n}: {td} != {d_val}"
        assert pmx == pk_val, f"below-2^35 peak mismatch at {p_n}: {pmx} != {pk_val}"
        assert f"{rmx / r_n:.5e}" == r_s, f"below-2^35 ratio mismatch at {r_n}: {rmx / r_n:.5e} != {r_s}"
        cur = hi
        if d_val > md35:
            md35, mn35 = d_val, d_n
        chunks_seen += 1
        idx35 += 5
    assert idx35 == len(lines_35) - 1 and lines_35[idx35] == "ALL DONE", "below-2^35 missing/trailing lines around ALL DONE"
    assert chunks_seen == 6 and cur == (1 << 35), "below-2^35 incomplete"
    assert md35 == 259 and mn35 == 2908181973
    # Starts below 4, which the sweep skipped: 1 and 2 enter the cycle {3, 12, 6}, and 3 is on it.
    assert (step(1), step(6), step(2)) == (6, 3, 1) and (step(3), step(12)) == (12, 6)

    # 2. [2^35, 2^36) contiguous 8 chunks (total block parser: binds EVERY block's result range to its START header BEFORE selection)
    lines_36 = [ln.strip() for ln in (data_dir / "sweeps_ext.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    oct36: dict[int, tuple[int, int, int, int, int, int]] = {}
    seen_completed_36: set[tuple[int, int, int]] = set()
    idx36 = 0
    while idx36 < len(lines_36) and lines_36[idx36] != "ALLDONE":
        m_st = re.fullmatch(r"START \S+ a=(\d+) \[(\d+),(\d+)\)", lines_36[idx36])
        assert m_st, f"sweeps_ext unexpected line: {lines_36[idx36]}"
        a_val, lo, hi = int(m_st.group(1)), int(m_st.group(2)), int(m_st.group(3))
        assert hi > lo, f"sweeps_ext non-advancing START interval [{lo},{hi})"
        idx36 += 1
        body: list[str] = []
        while idx36 < len(lines_36) and not lines_36[idx36].startswith("START ") and lines_36[idx36] != "ALLDONE":
            body.append(lines_36[idx36])
            idx36 += 1
        if (
            len(body) == 4
            and body[0] == "time: command terminated abnormally"
            and re.fullmatch(r"real [0-9.]+", body[1])
            and re.fullmatch(r"user [0-9.]+", body[2])
            and re.fullmatch(r"sys [0-9.]+", body[3])
        ):
            continue
        assert (
            len(body) == 5
            and re.fullmatch(r"real [0-9.]+", body[1])
            and re.fullmatch(r"user [0-9.]+", body[2])
            and re.fullmatch(r"sys [0-9.]+", body[3])
        ), f"sweeps_ext malformed block for a={a_val} [{lo},{hi})"
        m_res = re.fullmatch(
            r"a=(\d+) range=\[(\d+),(\d+)\) maxdescent=(\d+) at n=(\d+) peakbits=(\d+) at n=(\d+) gmp=(\d+)",
            body[0],
        )
        m_ex = re.fullmatch(r"EXIT (\d+)", body[4])
        assert m_res and m_ex, f"sweeps_ext invalid result/exit in [{lo},{hi})"
        r_a = int(m_res.group(1))
        rlo, rhi = int(m_res.group(2)), int(m_res.group(3))
        d_v, n_v = int(m_res.group(4)), int(m_res.group(5))
        pb_v, pbn_v = int(m_res.group(6)), int(m_res.group(7))
        gmp_v, ex_v = int(m_res.group(8)), int(m_ex.group(1))
        first_odd = lo | 1  # first odd integer >= lo
        blk_key = (a_val, lo, hi)
        assert r_a == a_val, f"sweeps_ext a mismatch {r_a} != {a_val} in [{lo},{hi})"
        assert ex_v == 0, f"sweeps_ext chunk a={a_val} [{lo},{hi}) non-zero exit {ex_v}"
        assert rlo == first_odd and rhi == hi, f"sweeps_ext range [{rlo},{rhi}) does not match header [{first_odd},{hi})"
        assert blk_key not in seen_completed_36, f"sweeps_ext duplicate completed block a={a_val} [{lo},{hi})"
        seen_completed_36.add(blk_key)
        if a_val == 3 and lo < (1 << 35):
            assert hi <= (1 << 35), f"sweeps_ext lower a=3 block [{lo},{hi}) crosses 2^35"
        if a_val == 3 and lo >= (1 << 35):
            assert lo not in oct36, f"[2^35,2^36) duplicate completed chunk at {lo}"
            assert hi <= (1 << 36), f"[2^35,2^36) chunk [{lo},{hi}) exceeds 2^36"
            assert gmp_v == 0, f"[2^35,2^36) chunk [{lo},{hi}) unexpected gmp={gmp_v}"
            oct36[lo] = (hi, rlo, d_v, n_v, pb_v, pbn_v)
    assert idx36 == len(lines_36) - 1 and lines_36[idx36] == "ALLDONE", "sweeps_ext missing/trailing lines around ALLDONE"
    cur36, vis36, md36, mn36, mpb36 = 1 << 35, 0, 0, 0, 0
    for lo_k, (hi, rlo, d_v, n_v, pb_v, pbn_v) in sorted(oct36.items()):
        assert lo_k == cur36, f"[2^35,2^36) partition mismatch (gap or overlap): expected {cur36}, got {lo_k}"
        assert hi > lo_k, f"[2^35,2^36) non-advancing cursor at {lo_k}"
        assert rlo <= n_v < hi and (n_v & 1) == 1, f"[2^35,2^36) descent witness {n_v} outside odd [{rlo},{hi})"
        assert rlo <= pbn_v < hi and (pbn_v & 1) == 1, f"[2^35,2^36) peak witness {pbn_v} outside odd [{rlo},{hi})"
        td, _, _ = descent_stats(n_v)
        _, _, pbd = descent_stats(pbn_v)
        assert td == d_v, f"[2^35,2^36) descent mismatch at {n_v}: {td} != {d_v}"
        assert pbd == pb_v, f"[2^35,2^36) peakbits mismatch at {pbn_v}: {pbd} != {pb_v}"
        if d_v > md36:
            md36, mn36 = d_v, n_v
        if pb_v > mpb36:
            mpb36 = pb_v
        vis36 += 1
        cur36 = hi
    assert cur36 == (1 << 36) and vis36 == len(oct36) == 8
    assert md36 == 247 and mn36 == 46081332561 and mpb36 == 72

    # 3. 10^6 and 10^8 sweeps (single exact summary row each)
    l1e6 = [ln.strip() for ln in (data_dir / "sweep_a3_1e6.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    l1e8 = [ln.strip() for ln in (data_dir / "sweep_a3_1e8.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(l1e6) == 1 and len(l1e8) == 1, "unexpected extra lines in 10^6 or 10^8 sweep log"
    m6 = re.fullmatch(
        r"a=3 N=1000000 ends_at_1or2=0 ends_main=1000000 longest=(\d+) at n=(\d+) max\(peak/n\)=([0-9.e+-]+) at n=(\d+) fallback=0",
        l1e6[0],
    )
    m8 = re.fullmatch(
        r"a=3 N=100000000 ends_at_1or2=0 ends_main=100000000 longest=(\d+) at n=(\d+) max\(peak/n\)=([0-9.e+-]+) at n=(\d+) fallback=0",
        l1e8[0],
    )
    assert m6 and m8, "missing 10^6 or 10^8 summary row"
    n6_ent, n6_pk = int(m6.group(2)), int(m6.group(4))
    assert 1 <= n6_ent <= 1_000_000 and 1 <= n6_pk <= 1_000_000
    assert int(m6.group(1)) == first_loop_entry(n6_ent) == 157 and n6_ent == 764837
    r10 = peak_to_start(n6_pk)
    assert n6_pk == (4**10 - 1) // 3 and m6.group(3) == f"{r10:.3e}", f"10^6 max(peak/n) mismatch: {m6.group(3)} vs {r10:.3e}"
    n8_ent, n8_pk = int(m8.group(2)), int(m8.group(4))
    assert 1 <= n8_ent <= 100_000_000 and 1 <= n8_pk <= 100_000_000
    assert int(m8.group(1)) == first_loop_entry(n8_ent) == 236 and n8_ent == 98193693
    r14 = peak_to_start(n8_pk)
    assert n8_pk == (4**14 - 1) // 3 and m8.group(3) == f"{r14:.3e}", f"10^8 max(peak/n) mismatch: {m8.group(3)} vs {r14:.3e}"
    assert f"{r14 / 1e8:.2f}" == "6.06"

    # 4. Exact 2-adic cycle exclusion 1 <= L <= 24
    cyc_files = [
        "cyc_a3_L1-16.txt",
        "cyc_a3_L17-22.txt",
        "cyc_a3_L23.txt",
        "cyc_a3_L24_part0.txt",
        "cyc_a3_L24_part1.txt",
        "cyc_a3_L24_part2.txt",
        "cyc_a3_L24_part3.txt",
        "cyc_a3_L24_part4.txt",
    ]
    by_L: dict[int, dict[str, int]] = {}
    l24_shards: list[tuple[int, int]] = []
    maxcols = 0
    for fn in cyc_files:
        pending_witnesses: dict[int, int] = {}
        for raw_line in (data_dir / fn).read_text(encoding="utf-8").splitlines():
            line = raw_line.strip()
            if not line:
                continue
            m_int = re.fullmatch(r"L=(\d+) integer p=([01]+) x0=(\d+) cols=(\d+)", line)
            if m_int:
                Li, pat, x0 = int(m_int.group(1)), m_int.group(2), int(m_int.group(3))
                assert Li % 2 == 0 and x0 == 3 and pat == "10" * (Li // 2), f"unexpected cycle {line}"
                pending_witnesses[Li] = pending_witnesses.get(Li, 0) + 1
                continue
            m_sum = re.fullmatch(
                r"L=(\d+)(?: range=\[([0-9a-f]+),([0-9a-f]+)\))? necklaces\(nonzero\)=(\d+) integer=(\d+) undecided=(\d+) maxcols=(\d+) at p=[0-9a-f]+",
                line,
            )
            assert m_sum, f"unrecognized cycle log line in {fn}: {line}"
            Li = int(m_sum.group(1))
            int_cnt = int(m_sum.group(5))
            seen_wit = pending_witnesses.pop(Li, 0)
            assert seen_wit == int_cnt, f"{fn} L={Li} witness count {seen_wit} != summary integer={int_cnt}"
            rec = by_L.setdefault(Li, {"n": 0, "i": 0, "u": 0})
            rec["n"] += int(m_sum.group(4))
            rec["i"] += int_cnt
            rec["u"] += int(m_sum.group(6))
            maxcols = max(maxcols, int(m_sum.group(7)))
            if Li == 24 and m_sum.group(2):
                l24_shards.append((int(m_sum.group(2), 16), int(m_sum.group(3), 16)))
        assert not pending_witnesses, f"{fn} leftover unmatched witness lines: {pending_witnesses}"
    l24_shards.sort()
    scur = 1
    for slo, shi in l24_shards:
        assert slo == scur and shi > slo, f"L=24 shard gap or non-advancing [{hex(slo)},{hex(shi)}) at {hex(scur)}"
        scur = shi
    assert scur == (1 << 24), "L=24 shards incomplete"
    for Li in range(1, 25):
        rec = by_L[Li]
        assert rec["n"] == nonzero_necklaces(Li), f"L={Li} necklace count mismatch"
        assert rec["u"] == 0, f"L={Li} undecided={rec['u']}"
        assert rec["i"] == (1 if Li % 2 == 0 else 0), f"L={Li} integer count mismatch"
    c23_lines = [ln.strip() for ln in (data_dir / "cycles_L23.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    c23_s1: dict[int, tuple[int, int, int]] = {}
    c23_s2: dict[int, int] = {}
    c23_seen: set[tuple[int, int]] = set()
    i23 = 0
    while i23 < len(c23_lines) and c23_lines[i23] != "ALLDONE":
        m_st23 = re.fullmatch(r"START \S+ s=(\d+) L=23 v=\[(\d+),(\d+)\)", c23_lines[i23])
        assert m_st23, f"cycles_L23 unexpected line: {c23_lines[i23]}"
        s_val, vlo, vhi = int(m_st23.group(1)), int(m_st23.group(2)), int(m_st23.group(3))
        assert s_val in (1, 2), f"cycles_L23 unexpected s={s_val}"
        assert vhi > vlo, f"cycles_L23 non-advancing shard [{vlo},{vhi})"
        assert (s_val, vlo) not in c23_seen, f"cycles_L23 duplicate shard s={s_val} vlo={vlo}"
        c23_seen.add((s_val, vlo))
        i23 += 1
        b23: list[str] = []
        while i23 < len(c23_lines) and not c23_lines[i23].startswith("START ") and c23_lines[i23] != "ALLDONE":
            b23.append(c23_lines[i23])
            i23 += 1
        assert len(b23) >= 5 and b23[-1] == "EXIT 0", f"cycles_L23 block s={s_val} [{vlo},{vhi}) failed/malformed"
        assert (
            re.fullmatch(r"real [0-9.]+", b23[-4])
            and re.fullmatch(r"user [0-9.]+", b23[-3])
            and re.fullmatch(r"sys [0-9.]+", b23[-2])
        ), f"cycles_L23 timing malformed for s={s_val} [{vlo},{vhi})"
        m_sum23 = re.fullmatch(
            rf"L=23 vrange=\[{vlo},{vhi}\) necklaces=(\d+) integer=(\d+) maxcols=(\d+) at pattern=0x[0-9a-f]+",
            b23[-5],
        )
        assert m_sum23, f"cycles_L23 summary mismatch for s={s_val} [{vlo},{vhi}): {b23[-5]}"
        n_cnt, i_cnt = int(m_sum23.group(1)), int(m_sum23.group(2))
        prefix_lines = b23[:-5]
        for pln in prefix_lines:
            assert re.fullmatch(r"L=23 pattern\(LSB=p0\)=[01]{23} x0=\d+ \(mu=\d+\)", pln), f"cycles_L23 unexpected line in s={s_val} [{vlo},{vhi}): {pln}"
        has_zero = vlo <= 0 < vhi
        if s_val == 1:
            expected_i = 1 if has_zero else 0
            assert not prefix_lines, f"cycles_L23 unexpected witness row in s=1 [{vlo},{vhi})"
            assert i_cnt == expected_i, f"cycles_L23 s=1 [{vlo},{vhi}) integer={i_cnt} != {expected_i}"
            c23_s1[vlo] = (vhi, n_cnt, i_cnt)
        else:
            expected_wit = i_cnt - (1 if has_zero else 0)
            assert len(prefix_lines) == expected_wit, f"cycles_L23 s=2 [{vlo},{vhi}) witness count {len(prefix_lines)} != {expected_wit}"
            c23_s2[vlo] = vhi
    assert i23 == len(c23_lines) - 1 and c23_lines[i23] == "ALLDONE", "cycles_L23 missing/trailing lines around ALLDONE"
    c23_cur, c23_vis, c23_n_sum, c23_i_sum = 0, 0, 0, 0
    for vlo_k, (vhi, n_cnt, i_cnt) in sorted(c23_s1.items()):
        assert vlo_k == c23_cur, f"cycles_L23 s=1 partition mismatch (gap or overlap): expected {c23_cur}, got {vlo_k}"
        assert vhi > vlo_k, f"cycles_L23 s=1 non-advancing cursor at {vlo_k}"
        c23_n_sum += n_cnt
        c23_i_sum += i_cnt
        c23_vis += 1
        c23_cur = vhi
    c23_s2_cur, c23_s2_vis = 0, 0
    for vlo_k, vhi in sorted(c23_s2.items()):
        assert vlo_k == c23_s2_cur, f"cycles_L23 s=2 partition mismatch (gap or overlap): expected {c23_s2_cur}, got {vlo_k}"
        assert vhi > vlo_k, f"cycles_L23 s=2 non-advancing cursor at {vlo_k}"
        c23_s2_vis += 1
        c23_s2_cur = vhi
    assert c23_vis == len(c23_s1) == 4 and c23_cur == (1 << 23) and (c23_n_sum - 1) == nonzero_necklaces(23) and c23_i_sum == 1
    assert c23_s2_vis == len(c23_s2) == 4 and c23_s2_cur == (1 << 23)

    # 5. Stress tests & drift logs
    sh_raw = [ln.strip() for ln in (data_dir / "shadow_a3_K2048.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    sh_rows = []
    sh_labels = []
    for line in sh_raw:
        m = re.fullmatch(r"(\S+)\s+bits=(\d+) steps=\d+ peakbits=\d+ ratio=[0-9.]+ end=(\d+)", line)
        assert m, f"malformed shadow row: {line}"
        sh_labels.append(m.group(1))
        sh_rows.append((int(m.group(2)), int(m.group(3))))
    assert len(sh_rows) == 2367 and len(set(sh_labels)) == 2367, "shadow row or distinct-label count mismatch"
    assert all(end in (3, 6, 12) for _, end in sh_rows)
    assert min(b for b, _ in sh_rows) == 2 and max(b for b, _ in sh_rows) == 3072
    assert sum(1 for b, _ in sh_rows if b == 2048) == 383

    sp_raw = [ln.strip() for ln in (data_dir / "special_a3.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    sp_rows = []
    sp_labels = []
    for line in sp_raw:
        m = re.fullmatch(r"(\S+)\s+bits=(\d+) steps=\d+ peakbits=\d+ ratio=[0-9.]+ end=(\d+)", line)
        assert m, f"malformed special row: {line}"
        sp_labels.append(m.group(1))
        sp_rows.append((int(m.group(2)), int(m.group(3))))
    assert len(sp_rows) == 4648 and len(set(sp_labels)) == 4648, "special row or distinct-label count mismatch"
    assert all(end in (3, 6, 12) for _, end in sp_rows)
    assert max(b for b, _ in sp_rows) == 8478

    r262_lines = [ln.strip() for ln in (data_dir / "rand262144_a3.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(r262_lines) == 1, f"expected 1 row in rand262144_a3.txt, got {len(r262_lines)}"
    m_r262 = re.fullmatch(
        r"rand262144_\d+ bits=(\d+) steps=\d+ peakbits=\d+ ratio=[0-9.]+ end=(\d+)",
        r262_lines[0],
    )
    assert m_r262 and int(m_r262.group(1)) == 262144 and int(m_r262.group(2)) in (3, 6, 12), f"bad rand262144 row: {r262_lines[0]}"

    p2_lines = [ln.strip() for ln in (data_dir / "phase2.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    p2_by_id: dict[int, tuple[float, float]] = {}
    p2_sums: list[tuple[str, str, str, str]] = []
    for ln in p2_lines:
        if not ln.startswith("a=3 "):
            continue
        m_orb = re.fullmatch(
            r"a=3 orbit (\d+): phase-1 drift ([+-][0-9.]+) bits/step; phase-2 drift ([+-][0-9.]+); ones density at step \d+: [0-9.]+, in phase 2: [0-9.]+",
            ln,
        )
        if m_orb:
            oid = int(m_orb.group(1))
            assert oid not in p2_by_id, f"duplicate phase2 orbit {oid}"
            p2_by_id[oid] = (float(m_orb.group(2)), float(m_orb.group(3)))
            continue
        m_sum = re.fullmatch(
            r"a=3 phase-1 drift ([+-][0-9.]+) \+- ([0-9.]+) \(SE\) bits/step; phase-2 drift ([+-][0-9.]+) \+- ([0-9.]+)",
            ln,
        )
        assert m_sum, f"unrecognized a=3 line in phase2.txt: {ln}"
        p2_sums.append((m_sum.group(1), m_sum.group(2), m_sum.group(3), m_sum.group(4)))
    assert set(p2_by_id) == set(range(8)) and len(p2_sums) == 1
    p2_vals = [p2_by_id[i] for i in range(8)]
    m1 = sum(a for a, _ in p2_vals) / 8
    m2 = sum(b for _, b in p2_vals) / 8
    se1 = math.sqrt(sum((a - m1) ** 2 for a, _ in p2_vals) / 7 / 8)
    se2 = math.sqrt(sum((b - m2) ** 2 for _, b in p2_vals) / 7 / 8)
    assert f"{m1:+.4f}" == "+0.0038" and f"{se1:.4f}" == "0.0019"
    assert f"{m2:+.4f}" == "-0.3990" and f"{se2:.4f}" == "0.0027"
    assert p2_sums[0] == (f"{m1:+.4f}", f"{se1:.4f}", f"{m2:+.4f}", f"{se2:.4f}"), "phase2 summary mismatch"

    rr_lines = [ln.strip() for ln in (data_dir / "phase_rr_a3.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    rr_ids = set()
    for ln in rr_lines:
        m_rr = re.fullmatch(
            r"a=3 b=4096 #(\d+) steps=\d+ \([0-9.]+ b\) peak=\d+ bits \([0-9.]+ b\) at step \d+ \([0-9.]+ b\) drift\[0,1\.4b\)=([+-][0-9.]+) drift\[1\.8b,end\)=([+-][0-9.]+)",
            ln,
        )
        assert m_rr and int(m_rr.group(1)) not in rr_ids, f"bad or duplicate phase_rr_a3 row: {ln}"
        rr_ids.add(int(m_rr.group(1)))
    assert rr_ids == set(range(4))

    sf_lines = [ln.strip() for ln in (data_dir / "slowfam_a3.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    sf_map: dict[tuple[int, int], float] = {}
    for ln in sf_lines:
        m_sf = re.fullmatch(
            r"a=3 K=(\d+) 1\^(\d+),0\s+steps=\d+ \([0-9.]+/bit\) peak=[0-9.]+ b at step \d+ \([0-9.]+ b\) post-peak drift ([+-][0-9.]+)",
            ln,
        )
        assert m_sf, f"malformed slowfam row: {ln}"
        key = (int(m_sf.group(1)), int(m_sf.group(2)))
        assert key not in sf_map, f"duplicate slowfam key {key}"
        sf_map[key] = float(m_sf.group(3))
    assert len(sf_map) == 45
    assert [sf_map[(K, 9)] for K in (1024, 4096, 16384)] == [-0.1905, -0.1803, -0.1785]
    assert [sf_map[(K, 3)] for K in (1024, 4096, 16384)] == [-0.2644, -0.2618, -0.2611]

    # 6. Dossier log presence + strict unique-identity summary-row parsing of drift.out & sweep.out (fail-closed)
    assert dossier.is_dir(), f"required dossier log directory missing: {dossier}"
    for req in ("drift.out", "sweep.out"):
        assert (dossier / req).is_file(), f"required dossier file missing: {dossier / req}"

    def parse_unique_colon_rows(path: Path) -> dict[str, str]:
        rows: dict[str, str] = {}
        for raw_ln in path.read_text(encoding="utf-8").splitlines():
            ln = raw_ln.strip()
            if not ln or ln.startswith("wrote "):
                continue
            assert ":" in ln, f"unrecognized dossier line in {path.name}: {ln}"
            ident, payload = ln.split(":", 1)
            ident = ident.strip()
            payload = payload.strip()
            assert ident not in rows, f"duplicate or conflicting summary row in {path.name} for {ident!r}"
            rows[ident] = payload
        return rows

    drows = parse_unique_colon_rows(dossier / "drift.out")
    expected_xor_starts = [
        ("0", "+0.0028", "0.3345", "-0.4107", "0.1964"),
        ("1", "-0.0126", "0.3296", "-0.3880", "0.2040"),
        ("2", "+0.0056", "0.3352", "-0.4043", "0.1986"),
        ("3", "+0.0066", "0.3355", "-0.4169", "0.1944"),
    ]
    for idx_s, d1_s, q1_s, d2_s, q2_s in expected_xor_starts:
        ident = f"XOR rule, start {idx_s}"
        assert ident in drows, f"drift.out missing {ident}"
        pat = rf"^phase 1 drift {re.escape(d1_s)} bits/step, odd share {re.escape(q1_s)}; phase 2 drift {re.escape(d2_s)}, odd share {re.escape(q2_s)}; \d+ plain steps to fall below 2\^64$"
        assert re.fullmatch(pat, drows[ident]), f"drift.out {ident} mismatch: {drows[ident]}"
    assert drows.get("XOR rule, mean of 4") == "phase 1 drift +0.0006, odd share 0.3337; phase 2 drift -0.4050, odd share 0.1983", "drift.out XOR mean mismatch"
    assert drows.get("ordinary Collatz, mean of 4") == "phase 1 drift -0.1334, odd share 0.3353; phase 2 drift -0.1373, odd share 0.3337", "drift.out Collatz mean mismatch"
    assert drows.get("fair coins (odd share 1/3)") == "XOR rule 3q - 1 = +0.0000; Collatz log2(3) q - (1 - q) = -0.1383 bits per plain step", "drift.out fair-coin mismatch"

    srows = parse_unique_colon_rows(dossier / "sweep.out")
    xor_sw_id = "XOR rule (to enter 3, 12, 6), starts 1..200000"
    col_sw_id = "ordinary Collatz (to 1), starts 1..200000"
    assert srows.get(xor_sw_id) == "all arrive: True; longest 143 steps at n = 179477; mean 52.7 steps; largest peak/start 7.864e+05 at n = 87381", "sweep.out XOR 200k summary mismatch"
    assert srows.get(col_sw_id) == "all arrive: True; longest 382 steps at n = 156159; mean 114.7 steps; largest peak/start 1.079e+05 at n = 159487", "sweep.out Collatz 200k summary mismatch"

    print(
        f"EXTERNAL LOG AUDIT PASSED: [1,2^35) 6/6 chunks (odd n >= 5; 1, 2, 3 checked directly) + [2^35,2^36) 8/8 chunks (live max 259, 247, peak 72b); "
        f"10^8 live max 236 & A_14 6.06e8; L<=24 Burnside 364723/699251 (maxcols {maxcols}, 0 undecided); "
        f"shadows 2367 (2..3072b, 383 at 2048b); special 4648 (<=8478b); 16384b +0.0038+-0.0019 / -0.3990+-0.0027."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
