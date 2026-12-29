#!/usr/bin/env python3
"""Hermetic exact-integer computation and verification script for XOR Collatz.

Independently computes and verifies every worked example, carry identity, finite
companion-theorem check, exhaustive convergence sweep through 2^18 = 262,144 (plus
classical Collatz comparison through 200,000), exact 2-adic column-automaton short-cycle
exclusion (1 <= L <= 12 shortcut steps), deterministic two-phase drift measurement on
four 2,048-bit starts (seed 20261119), the Section 1 Python box verbatim, and 4/4
negative-mutation controls. Uses Python standard library only and emits every computed
number and generated table via `ouropen_emit.Emitter`. For the larger ranges (starts
below 2^36, cycles through L = 24) it reads the archived logs in data/ and checks their
intervals, exit records, counts and recorded extremal orbits; it does not repeat those runs.
"""

from __future__ import annotations

import math
import random
import re
from pathlib import Path

from ouropen_emit import Emitter

LOOP = (3, 12, 6)
LOOP_SET = frozenset(LOOP)
LOG2_3 = math.log2(3.0)


def h(n: int) -> int:
    """Odd branch: (3n + 1) XOR (2n)."""
    return (3 * n + 1) ^ (2 * n)


def step(n: int) -> int:
    """One plain step of the XOR Collatz map T."""
    return (n >> 1) if (n & 1) == 0 else h(n)


def shortcut(n: int) -> int:
    """One shortcut step S: halve even n; send odd n to h(n) / 2."""
    return (n >> 1) if (n & 1) == 0 else (h(n) >> 1)


def collatz(n: int) -> int:
    """One plain step of the classical 3n + 1 map."""
    return (n >> 1) if (n & 1) == 0 else (3 * n + 1)


def swapped_step(n: int) -> int:
    """Swapped-order companion: halve even n; send odd n to (n XOR 2n) + 1."""
    return (n >> 1) if (n & 1) == 0 else ((n ^ (n << 1)) + 1)


def orbit(n: int, rule=step, stop=LOOP_SET, cap: int = 10_000_000) -> list[int]:
    """Return orbit list from n up to first hit in stop."""
    out = [n]
    while out[-1] not in stop:
        if len(out) > cap:
            raise RuntimeError(f"Orbit from {n} exceeded cap {cap}")
        out.append(rule(out[-1]))
    return out


def in_11_regime(x: int) -> bool:
    """True if and only if x >= 3 has leading binary digits 11."""
    return x >= 3 and (x >> (x.bit_length() - 2)) == 3


def clmul(a: int, b: int) -> int:
    """Carry-less multiplication over F_2[x] encoded as binary integers."""
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        b >>= 1
    return out


def poly_at_16(p: int) -> int:
    """Evaluate a binary polynomial p in F_2[x] (0/1 coeffs) at x = 16."""
    out = 0
    place = 1
    while p:
        if p & 1:
            out += place
        place <<= 4
        p >>= 1
    return out


def poly_step(p: int) -> int:
    """Carry-less polynomial Collatz step P -> (x + 1)P + 1 over F_2[x]."""
    return clmul(0b11, p) ^ 1


def carries_2n_np1(n: int) -> list[int]:
    """Return bit positions where a carry enters when adding 2n + (n + 1)."""
    a = 2 * n
    b = n + 1
    c = 0
    pos = []
    width = (a + b).bit_length()
    for k in range(width):
        if c:
            pos.append(k)
        s = ((a >> k) & 1) + ((b >> k) & 1) + c
        c = s >> 1
    return pos


def format_tex_int(n: int) -> str:
    """Group digits in threes with LaTeX braces, including 4-digit integers."""
    sign = "-" if n < 0 else ""
    return sign + f"{abs(n):,}".replace(",", "{,}")


class GroupedEmitter(Emitter):
    """Emitter whose integer values format with three-digit grouping."""

    def emit(self, key: str, value, **kwargs):
        plain_int = isinstance(value, int) and not isinstance(value, bool)
        if plain_int and kwargs.get("tex") is None and not kwargs.get("fmt"):
            kwargs["tex"] = format_tex_int(value)
        return super().emit(key, value, **kwargs)


def parity_vector(n: int, k: int) -> tuple[int, ...]:
    bits = []
    for _ in range(k):
        bits.append(n & 1)
        n = shortcut(n)
    return tuple(bits)


def check_examples_and_identities(e: GroupedEmitter) -> None:
    # 3-cycle
    e.check("three_cycle", h(3) == 12 and step(3) == 12 and step(12) == 6 and step(6) == 3)

    # Odd step from 25
    h25 = h(25)
    c25 = carries_2n_np1(25)
    e.check("h25_exact", 3 * 25 + 1 == 76 and 2 * 25 == 50 and h25 == 126 and c25 == [2, 5, 6])
    e.emit("ratio_h25", f"{h25 / 25:.2f}", tex=f"{h25 / 25:.2f}", note="Ratio h(25) / 25 = 126 / 25")

    # Full orbit of 5 and generated Table 1 (odd steps along orbit of 5)
    orb5 = orbit(5, stop=frozenset({3}))
    e.check("orbit5_exact", orb5 == [5, 26, 13, 50, 25, 126, 63, 192, 96, 48, 24, 12, 6, 3])
    entry5 = len(orbit(5, stop=LOOP_SET)) - 1
    steps5 = len(orb5) - 1
    odd5 = sum(x & 1 for x in orb5[:-1])
    even5 = steps5 - odd5
    peak5 = max(orb5)
    peak5_step = orb5.index(peak5)
    e.check("orbit5_stats", steps5 == 13 and entry5 == 11 and odd5 == 4 and even5 == 9 and peak5 == 192 and peak5_step == 7)
    e.check("carries5", carries_2n_np1(5) == [2, 3, 4])

    table1_rows = []
    for x in orb5[:-1]:
        if x & 1:
            a = 3 * x + 1
            b = 2 * x
            y = h(x)
            w = max(a.bit_length(), b.bit_length(), y.bit_length())
            table1_rows.append(
                f"${x}$ & ${a} = {a:0{w}b}_2$ & ${b} = {b:0{w}b}_2$ & ${y:0{w}b}_2 = {y}$ \\\\"
            )
    e.emit_table("orbit5_rows", "\n".join(table1_rows))

    # Exact carry identity and bounds for all odd n < 100,000
    odd_limit = 100_000
    ok_id = True
    for n in range(1, odd_limit, 2):
        hn = h(n)
        rhs = n + 1 + 2 * ((2 * n) & ~(3 * n + 1))
        v = ((n + 1) & -(n + 1)).bit_length() - 1
        if not (hn == rhs and (hn & 1) == 0 and hn >= n + 1 + (1 << (v + 1)) >= n + 5 and hn <= 5 * n + 1):
            ok_id = False
            break
    e.check("carry_identity_100k", ok_id)


def check_companion_theorems(e: GroupedEmitter) -> None:
    # Thm 1: Fair-parity bijection for 1 <= k <= 12
    max_res = 0
    for k in range(1, 13):
        m = 1 << k
        seen = set()
        for r in range(m):
            v1 = parity_vector(r + m, k)
            v2 = parity_vector(r + 7 * m, k)
            e.check(f"parity_mod_{k}_{r}" if r == 0 else "parity_mod_ok", v1 == v2) if r == 0 else None
            if v1 != v2:
                raise AssertionError(f"mod invariance failed at k={k}, r={r}")
            seen.add(v1)
        if len(seen) != m:
            raise AssertionError(f"bijection failed at k={k}")
        max_res = m
    e.check("thm1_bijection_le12", max_res == 4096)
    e.emit("parity_residues_12", max_res, note="Residue classes verified at k = 12 for fair-parity bijection")

    # Thm 2: 11-regime invariance and universal entry for n < 2^16
    regime_count = 0
    max_entry = 0
    for x in range(3, 1 << 16):
        if in_11_regime(x):
            regime_count += 1
            y = step(x)
            want = x.bit_length() + (2 if (x & 1) else -1)
            if not (in_11_regime(y) and y.bit_length() == want):
                raise AssertionError(f"11-regime failed at x={x}")
    for n in range(1, 1 << 16):
        x, s = n, 0
        while not in_11_regime(x):
            x = step(x)
            s += 1
        if s > 2 * n.bit_length() - 1:
            raise AssertionError(f"entry bound failed at n={n}")
        if s > max_entry:
            max_entry = s
    e.check("thm2_11regime_16", regime_count == 32767 and max_entry == 19)
    e.emit("regime11_count_16", regime_count, note="Count of 11-regime integers below 2^16")
    e.emit("max_entry_16", max_entry, note="Maximum observed entry steps to 11-regime for 1 <= n < 2^16")

    # Prop 3: Mersenne collapse for 1 <= m <= 64
    for m in range(1, 65):
        n = (1 << m) - 1
        if h(n) != (3 << m):
            raise AssertionError(f"Mersenne h failed at m={m}")
        x, cnt = step(n), 1
        while x != 3:
            x = step(x)
            cnt += 1
        if cnt != m + 1:
            raise AssertionError(f"Mersenne steps failed at m={m}")
    e.check("prop3_mersenne_le64", True)

    # Thm 4: Alternating starts A_k = (4^k - 1)/3 for 1 <= k <= 64
    def g_map(b: int) -> int:
        return ((3 * b + 2) ^ (2 * b)) ^ 1

    poly_count = 1 << 10
    for p in range(poly_count):
        a = 6 * poly_at_16(p)
        if g_map(h(a)) != 6 * poly_at_16(poly_step(p)):
            raise AssertionError(f"base-16 step failed at p={p}")
    e.check("thm4_poly_deg10", True)
    e.emit("poly_deg10_count", poly_count, note="Polynomials of degree < 10 checked for base-16 step")

    for k in range(1, 65):
        ak = ((1 << (2 * k)) - 1) // 3
        x, xs = ak, ak
        for _ in range(4 * k):
            x = step(x)
        for _ in range(2 * k):
            xs = shortcut(xs)
        p = 1
        for _ in range(k):
            p = clmul(p, 0b11)
        dk = (p ^ 1) >> 1
        if not (x == xs == 6 * poly_at_16(dk)):
            raise AssertionError(f"A_k 4k-step identity failed at k={k}")
    e.check("thm4_ak_le64", True)

    # k = 2^j for j = 0 (exception) and j = 1..6
    a1_orb = orbit(1, stop=frozenset({3}))
    e.check("thm4_j0_exception", a1_orb == [1, 6, 3])
    alt_steps = []
    alt_ratios = {}
    alt_orbs = {}
    for j in range(1, 7):
        k = 1 << j
        ak = ((1 << (2 * k)) - 1) // 3
        orb = orbit(ak, stop=frozenset({3}))
        peak = max(orb)
        peak_step = orb.index(peak)
        if not (len(orb) - 1 == 8 * k - 3 and peak == (3 << (4 * k - 2)) and peak_step == 4 * k - 1):
            raise AssertionError(f"A_(2^{j}) failed")
        alt_steps.append(len(orb) - 1)
        alt_ratios[k] = peak / (ak * ak)
        alt_orbs[k] = (ak, orb, peak_step)
    e.check("thm4_pow2_j1_6", alt_steps == [13, 29, 61, 125, 253, 509])
    ak16, orb16, peak_step16 = alt_orbs[16]
    halvings16 = (len(orb16) - 1) - peak_step16
    for idx_j, val_s in enumerate(alt_steps, start=1):
        e.emit(f"alt_steps_j{idx_j}", val_s, note=f"Plain steps from A_(2^{idx_j}) to 3")
    e.emit("alt_bits_k16", ak16.bit_length(), note="Bit length of A_16")
    e.emit("alt_peak_step_k16", peak_step16, note="Step of peak 3 * 2^62 from A_16")
    e.emit("alt_halvings_k16", halvings16, note="Consecutive halvings from peak 3 * 2^62 to 3")
    e.emit("alt_ratio_k2", f"{alt_ratios[2]:.6f}", tex=f"{alt_ratios[2]:.6f}", note="peak / A_2^2 rounded to 6 decimals")
    e.emit("alt_ratio_k16", f"{alt_ratios[16]:.6f}", tex=f"{alt_ratios[16]:.6f}", note="peak / A_16^2 rounded to 6 decimals")

    # Thm 5: Swapped-order companion for 1 <= n <= 10,000
    c142 = 0
    c36 = 0
    for n in range(1, 10_001):
        orb = orbit(n, rule=swapped_step, stop=frozenset({1, 2, 4, 3, 6}))
        odds = [x for x in orb if (x & 1)]
        for u, v in zip(odds, odds[1:]):
            if v.bit_length() > u.bit_length():
                raise AssertionError(f"swapped odd length increased at n={n}")
        if orb[-1] in (1, 2, 4):
            c142 += 1
        else:
            c36 += 1
    e.check("thm5_swapped_10k", c142 + c36 == 10_000 and c142 == 7500 and c36 == 2500)
    e.emit("swapped_c142", c142, note="Count of 1 <= n <= 10,000 entering {1, 4, 2} under swapped map")
    e.emit("swapped_c36", c36, note="Count of 1 <= n <= 10,000 entering {3, 6} under swapped map")


def check_local_sweep(e: GroupedEmitter, limit: int = 1 << 18) -> None:
    memo = {3: 0, 6: 0, 12: 0}
    max_steps_200k = (-1, 0)
    sum_steps_200k = 0
    max_steps_all = (-1, 0)
    sum_steps_all = 0
    max_peak_val = (0, 0)

    for n in range(1, limit + 1):
        path = []
        x = n
        peak = n
        while x not in memo:
            path.append(x)
            x = step(x)
            if x > peak:
                peak = x
        base = memo[x]
        plen = len(path)
        for idx, v in enumerate(path):
            d = base + (plen - idx)
            if v <= limit:
                memo[v] = d
        d_n = memo[n]
        sum_steps_all += d_n
        if d_n > max_steps_all[0]:
            max_steps_all = (d_n, n)
        if peak > max_peak_val[0]:
            max_peak_val = (peak, n)
        if n <= 200_000:
            sum_steps_200k += d_n
            if d_n > max_steps_200k[0]:
                max_steps_200k = (d_n, n)

    # Classical Collatz comparison through 200,000
    cmemo = {1: 0}
    cmax_200k = (-1, 0)
    csum_200k = 0
    for n in range(1, 200_001):
        path = []
        x = n
        while x not in cmemo:
            path.append(x)
            x = collatz(x)
        base = cmemo[x]
        plen = len(path)
        for idx, v in enumerate(path):
            d = base + (plen - idx)
            if v <= 200_000:
                cmemo[v] = d
        d_n = cmemo[n]
        csum_200k += d_n
        if d_n > cmax_200k[0]:
            cmax_200k = (d_n, n)

    # Direct benchmark orbit verification
    orb_179 = orbit(179_477, stop=LOOP_SET)
    orb_87 = orbit(87_381, stop=LOOP_SET)
    orb_764 = orbit(764_837, stop=LOOP_SET)
    e.check(
        "benchmarks_exact",
        len(orb_179) - 1 == 143
        and orb_179[40] == 4_231_065_648
        and max(orb_179) == 4_231_065_648
        and sum(x & 1 for x in orb_179[:-1]) == 43
        and len(orbit(179_477, stop=frozenset({3}))) - 1 == 145
        and ((1 << 18) - 1) // 3 == 87_381
        and len(orb_87) - 1 == 109
        and orb_87[74] == 68_719_476_732
        and len(orbit(87_381, stop=frozenset({3}))) - 1 == 111
        and len(orb_764) - 1 == 157
        and orb_764[38] == 67_712_054_028
        and max(orb_764) == 67_712_054_028
        and sum(x & 1 for x in orb_764[:-1]) == 47
        and len(orbit(764_837, stop=frozenset({3}))) - 1 == 159,
    )
    e.check(
        "sweep_2_18_exact",
        max_steps_200k == (143, 179_477)
        and max_steps_all == (143, 179_477)
        and max_peak_val == (68_719_476_732, 87_381)
        and cmax_200k == (382, 156_159),
    )

    e.emit("sweep18_limit", limit, note="Upper bound 2^18 of local exhaustive Python sweep")
    e.emit("sweep18_longest", max_steps_all[0], note="Longest first loop entry over 1 <= n <= 2^18")
    e.emit("sweep18_longest_n", max_steps_all[1], note="Start achieving longest first loop entry over 1 <= n <= 2^18")
    e.emit("sweep18_peak", max_peak_val[0], note="Largest peak over 1 <= n <= 2^18")
    e.emit("sweep18_peak_n", max_peak_val[1], note="Start A_9 achieving largest peak over 1 <= n <= 2^18")
    e.emit("sweep200k_mean", f"{sum_steps_200k / 200_000:.2f}", tex=f"{sum_steps_200k / 200_000:.2f}", note="Mean steps to enter {3,6,12} over 1 <= n <= 200,000")
    e.emit("sweep18_mean", f"{sum_steps_all / limit:.2f}", tex=f"{sum_steps_all / limit:.2f}", note="Mean steps to enter {3,6,12} over 1 <= n <= 2^18")
    e.emit("collatz200k_max", cmax_200k[0], note="Classical Collatz maximum steps to hit 1 over 1 <= n <= 200,000")
    e.emit("collatz200k_max_n", cmax_200k[1], note="Start achieving classical Collatz maximum over 1 <= n <= 200,000")
    e.emit("collatz200k_mean", f"{csum_200k / 200_000:.1f}", tex=f"{csum_200k / 200_000:.1f}", note="Classical Collatz mean steps to hit 1 over 1 <= n <= 200,000")


def lyndon_necklaces(L: int) -> list[int]:
    """Generate all nonzero binary necklaces of length L (canonical least rotation)."""
    seen = set()
    mask = (1 << L) - 1
    out = []
    for p in range(1, 1 << L):
        best = p
        cur = p
        for _ in range(L - 1):
            cur = ((cur >> 1) | ((cur & 1) << (L - 1))) & mask
            if cur < best:
                best = cur
        if best not in seen:
            seen.add(best)
            out.append(best)
    return out


def decide_2adic_cycle(pat: int, L: int) -> int | None:
    """Decide whether shortcut parity pattern pat (length L) has a nonnegative integer cycle."""
    p_mask = pat
    mask = (1 << L) - 1

    def step_state(state):
        prev_x, carry = state
        rot_x = ((prev_x >> 1) | ((prev_x & 1) << (L - 1))) & mask
        cur_x = rot_x ^ (p_mask & carry)
        next_carry = p_mask & ((cur_x & prev_x) | (cur_x & carry) | (prev_x & carry))
        return (cur_x, next_carry)

    init = (p_mask, p_mask)
    power = 1
    lam = 1
    tortoise = init
    hare = step_state(init)
    while tortoise != hare:
        if power == lam:
            tortoise = hare
            power <<= 1
            lam = 0
        hare = step_state(hare)
        lam += 1

    if hare == (0, 0):
        x0 = p_mask & 1
        st = init
        bit = 1
        while st != (0, 0):
            prev_x, carry = st
            rot_x = ((prev_x >> 1) | ((prev_x & 1) << (L - 1))) & mask
            cur_x = rot_x ^ (p_mask & carry)
            if cur_x & 1:
                x0 |= 1 << bit
            st = step_state(st)
            bit += 1
        return x0
    return None


def check_short_cycles(e: GroupedEmitter, max_L: int = 12) -> None:
    total_necklaces = 0
    balanced_necklaces = 0
    integer_solutions = []
    for L in range(1, max_L + 1):
        for pat in lyndon_necklaces(L):
            total_necklaces += 1
            if (L % 2 == 0) and (pat.bit_count() == L // 2):
                balanced_necklaces += 1
            sol = decide_2adic_cycle(pat, L)
            if sol is not None:
                x = sol
                for i in range(L):
                    if (x & 1) != ((pat >> i) & 1):
                        raise AssertionError("parity mismatch on reconstructed cycle")
                    x = shortcut(x)
                if x != sol:
                    raise AssertionError("reconstructed value did not close cycle")
                integer_solutions.append((L, format(pat, f"0{L}b"), sol))
    ok = (
        total_necklaces == 789
        and balanced_necklaces == 123
        and len(integer_solutions) == 6
        and all(sol in (3, 6) and L % 2 == 0 for L, _, sol in integer_solutions)
    )
    e.check("cycles_2adic_le12", ok)
    e.emit("necklaces_le12", total_necklaces, note="Total nonzero binary necklaces for 1 <= L <= 12")
    e.emit("balanced_le12", balanced_necklaces, note="Balanced necklaces for even 2 <= L <= 12")
    e.emit("trivial_reps_le12", len(integer_solutions), note="Repetitions of 3 <-> 6 among 1 <= L <= 12")


def check_two_phase_drift(e: GroupedEmitter) -> None:
    b = 2048
    seed = 20261119
    rng = random.Random(seed)
    starts = [rng.getrandbits(b) | (1 << (b - 1)) for _ in range(4)]

    def trace(n, rule, floor=64):
        lengths = [n.bit_length()]
        odd = []
        while n.bit_length() > floor:
            odd.append(n & 1)
            n = rule(n)
            lengths.append(n.bit_length())
        return lengths, odd

    a1 = int(1.4 * b)
    a2 = int(1.8 * b)
    floor_cut = b // 4

    def phase_stats(lengths, odd):
        end = next((i for i, x in enumerate(lengths) if i > a2 and x < floor_cut), len(lengths) - 1)
        d1 = (lengths[a1] - lengths[0]) / a1
        d2 = (lengths[end] - lengths[a2]) / (end - a2)
        q1 = sum(odd[:a1]) / a1
        q2 = sum(odd[a2:end]) / (end - a2)
        return d1, d2, q1, q2, len(odd)

    xor_rows = [phase_stats(*trace(s, step)) for s in starts]
    col_rows = [phase_stats(*trace(s, collatz)) for s in starts]

    def mean_col(rows, idx):
        return sum(r[idx] for r in rows) / len(rows)

    xd1, xd2, xq1, xq2 = (mean_col(xor_rows, i) for i in range(4))
    cd1, cd2, cq1, cq2 = (mean_col(col_rows, i) for i in range(4))
    fair_col = LOG2_3 / 3.0 - 2.0 / 3.0

    e.check(
        "drift_exact_values",
        f"{xd1:+.4f}" == "+0.0006"
        and f"{xq1:.4f}" == "0.3337"
        and f"{xd2:+.4f}" == "-0.4050"
        and f"{xq2:.4f}" == "0.1983"
        and f"{3 * xq2 - 1:+.4f}" == "-0.4050"
        and f"{cd1:+.4f}" == "-0.1334"
        and f"{cd2:+.4f}" == "-0.1373"
        and f"{cq1:.4f}" == "0.3353"
        and f"{cq2:.4f}" == "0.3337"
        and f"{fair_col:+.4f}" == "-0.1383",
    )

    e.emit("drift_phase1_steps", a1, note="input_param: Phase-1 window length floor(1.4 * 2048)")
    e.emit("drift_phase2_start", a2, note="input_param: Phase-2 start step floor(1.8 * 2048)")
    e.emit("drift_phase2_floor", floor_cut, note="input_param: Phase-2 stopping bit-length threshold b / 4")
    e.emit("drift_xor_p1", f"{xd1:+.4f}", tex=f"{xd1:+.4f}", note="Mean XOR Phase-1 drift (bits/step)")
    e.emit("q_xor_p1", f"{xq1:.4f}", tex=f"{xq1:.4f}", note="Mean XOR Phase-1 odd share")
    e.emit("drift_xor_p2", f"{xd2:+.4f}", tex=f"{xd2:+.4f}", note="Mean XOR Phase-2 drift (bits/step)")
    e.emit("drift_xor_p2_short", f"{xd2:+.3f}", tex=f"{xd2:+.3f}", note="Mean XOR Phase-2 drift rounded to 3 decimals")
    e.emit("q_xor_p2", f"{xq2:.4f}", tex=f"{xq2:.4f}", note="Mean XOR Phase-2 odd share")
    e.emit("drift_col_p1", f"{cd1:+.4f}", tex=f"{cd1:+.4f}", note="Mean classical Collatz Phase-1 drift")
    e.emit("q_col_p1", f"{cq1:.4f}", tex=f"{cq1:.4f}", note="Mean classical Collatz Phase-1 odd share")
    e.emit("drift_col_p2", f"{cd2:+.4f}", tex=f"{cd2:+.4f}", note="Mean classical Collatz Phase-2 drift")
    e.emit("q_col_p2", f"{cq2:.4f}", tex=f"{cq2:.4f}", note="Mean classical Collatz Phase-2 odd share")
    e.emit("fair_collatz_drift", f"{fair_col:+.4f}", tex=f"{fair_col:+.4f}", note="Fair-coin classical Collatz drift log2(3)/3 - 2/3")

    trows = []
    for idx, r in enumerate(xor_rows):
        trows.append(
            f"XOR start ${idx}$ & ${r[0]:+.4f}$ & ${r[2]:.4f}$ & ${r[1]:+.4f}$ & ${r[3]:.4f}$ \\\\"
        )
    trows.append(r"\midrule")
    trows.append(f"XOR mean ($4$ runs) & ${xd1:+.4f}$ & ${xq1:.4f}$ & ${xd2:+.4f}$ & ${xq2:.4f}$ \\\\")
    trows.append(f"Collatz mean ($4$ runs) & ${cd1:+.4f}$ & ${cq1:.4f}$ & ${cd2:+.4f}$ & ${cq2:.4f}$ \\\\")
    trows.append(f"XOR fair-coin ($q = 1/3$) & $+0.0000$ & $0.3333$ & $+0.0000$ & $0.3333$ \\\\")
    e.emit_table("drift_rows", "\n".join(trows))


def check_section1_box_and_mutations(e: GroupedEmitter) -> None:
    # Section 1 Python box (verbatim)
    def T(n): return n // 2 if n % 2 == 0 else (3 * n + 1) ^ (2 * n)
    def to_three(n):
        seq = [n]
        while seq[-1] != 3: seq.append(T(seq[-1]))
        return seq
    assert T(3) == 12 and T(12) == 6 and T(6) == 3
    assert T(25) == 126 and len(to_three(5)) - 1 == 13
    assert len(to_three((1 << 16) - 1)) - 1 == 17
    e.check("section1_python_box", True)

    # 4/4 negative-mutation controls
    caught = 0
    def h_nocarry(n): return ((2 * n) ^ (n + 1)) ^ (2 * n)
    if h_nocarry(3) != 12 and h_nocarry(25) != 126:
        caught += 1
    orb1 = orbit(1, stop=frozenset({3}))
    if (len(orb1) - 1) != (8 * 1 - 3) and max(orb1) != (3 << (4 * 1 - 2)):
        caught += 1
    if (not in_11_regime(9)) and h(9).bit_length() != (9).bit_length() + 2:
        caught += 1
    if (
        swapped_step(1) == 4 and swapped_step(4) == 2 and swapped_step(2) == 1
        and swapped_step(3) == 6 and swapped_step(6) == 3
    ):
        caught += 1
    e.check("negative_mutations_4_of_4", caught == 4)
    e.emit("mutation_controls_caught", caught, auxiliary=True, note="Negative-mutation controls caught (4 of 4)")


def descent_stats(n: int) -> tuple[int, int, int]:
    """Return (steps_to_descent, max_value, max_bit_length) until T^t(n) < n."""
    cur = n
    t = 0
    mx = n
    while cur >= n:
        cur = step(cur)
        t += 1
        if cur > mx:
            mx = cur
    return t, mx, mx.bit_length()


def euler_phi(m: int) -> int:
    res = m
    x = m
    p = 2
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            res -= res // p
        p += 1
    if x > 1:
        res -= res // x
    return res


def nonzero_binary_necklaces(L: int) -> int:
    """Exact count of nonzero binary necklaces of length L via Burnside's lemma."""
    total = 0
    for d in range(1, L + 1):
        if L % d == 0:
            total += euler_phi(L // d) * (1 << d)
    assert total % L == 0
    return total // L - 1


def check_archived_external_logs(e: GroupedEmitter) -> None:
    """Audit all 19 archived external sweep, L<=24 cycle, and stress logs in data/."""
    data_dir = Path(__file__).resolve().parent / "data"

    # 1. Below-2^35 exact C sweep (total line-by-line state machine: binds every exit line to its own chunk)
    # The C program that wrote this log skips every start below 4 and every even start
    # (an even start falls at once). It follows each odd start n >= 5 until its orbit first
    # falls below n. "all descend" in the log and the maximum 259 are about those starts.
    # The starts 1 and 3 never fall below themselves: 3 lies on the cycle and 1 -> 6 -> 3.
    # They are checked here directly, with 2 -> 1.
    lines_35 = [ln.strip() for ln in (data_dir / "sweep_a3_2e35.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    cov_ok_35 = True
    cursor = 1
    max_d35, max_d35_n = 0, 0
    chunks_seen = 0
    idx35 = 0
    while idx35 < len(lines_35) and lines_35[idx35] != "ALL DONE":
        if lines_35[idx35].startswith("--- restart ") and chunks_seen == 1:
            idx35 += 1
            continue
        if idx35 + 4 >= len(lines_35):
            cov_ok_35 = False
            break
        m_ch = re.fullmatch(
            r"a=3 range \[(\d+),(\d+)\) all descend; max descent time (\d+) at n=(\d+); "
            r"max peak/n ([0-9.e+-]+) at n=(\d+); max peak (\d+) at n=(\d+)",
            lines_35[idx35],
        )
        m_r = re.fullmatch(r"real [0-9.]+", lines_35[idx35 + 1])
        m_u = re.fullmatch(r"user [0-9.]+", lines_35[idx35 + 2])
        m_s = re.fullmatch(r"sys [0-9.]+", lines_35[idx35 + 3])
        if not (m_ch and m_r and m_u and m_s):
            cov_ok_35 = False
            break
        lo, hi = int(m_ch.group(1)), int(m_ch.group(2))
        d_val, d_n = int(m_ch.group(3)), int(m_ch.group(4))
        r_s, r_n = m_ch.group(5), int(m_ch.group(6))
        pk_val, p_n = int(m_ch.group(7)), int(m_ch.group(8))
        expected_exit = "chunk 0 exit 0" if chunks_seen == 0 else f"chunk [{lo},{hi}) exit 0"
        if lines_35[idx35 + 4] != expected_exit:
            cov_ok_35 = False
        if hi <= lo or lo != cursor or not (lo <= d_n < hi and lo <= r_n < hi and lo <= p_n < hi):
            cov_ok_35 = False
        else:
            td, _, _ = descent_stats(d_n)
            _, rmx, _ = descent_stats(r_n)
            _, pmx, _ = descent_stats(p_n)
            if td != d_val or pmx != pk_val or f"{rmx / r_n:.5e}" != r_s:
                cov_ok_35 = False
        cursor = hi
        if d_val > max_d35:
            max_d35, max_d35_n = d_val, d_n
        chunks_seen += 1
        idx35 += 5
    cov_ok_35 = (
        cov_ok_35
        and idx35 == len(lines_35) - 1
        and lines_35[idx35] == "ALL DONE"
        and chunks_seen == 6
        and cursor == (1 << 35)
    )
    starts_below_4 = (step(1), step(6), step(2)) == (6, 3, 1) and (step(3), step(12)) == (12, 6)
    e.check("ext_sweep_below_2e35_log_and_live", starts_below_4 and cov_ok_35 and max_d35 == 259 and max_d35_n == 2908181973)
    e.emit("ext_desc_2e35", max_d35, note="Most steps until an orbit first falls below its start, over the odd starts 5 <= n < 2^35 (archived log; the recorded start is replayed here). The starts 1 and 3 never fall below themselves; they enter the cycle and are not counted")
    e.emit("ext_desc_2e35_n", max_d35_n, note="Odd start with the longest first descent for 5 <= n < 2^35")

    # 2. [2^35, 2^36) exact descent sweep (total block parser: binds EVERY block's result range to its START header BEFORE selection)
    lines_36 = [ln.strip() for ln in (data_dir / "sweeps_ext.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    ext_oct: dict[int, tuple[int, int, int, int, int, int]] = {}
    seen_completed_36: set[tuple[int, int, int]] = set()
    cov_ok_36 = True
    idx36 = 0
    while idx36 < len(lines_36) and lines_36[idx36] != "ALLDONE":
        m_st = re.fullmatch(r"START \S+ a=(\d+) \[(\d+),(\d+)\)", lines_36[idx36])
        if not m_st:
            cov_ok_36 = False
            break
        a_val, lo, hi = int(m_st.group(1)), int(m_st.group(2)), int(m_st.group(3))
        if hi <= lo:
            cov_ok_36 = False
        idx36 += 1
        body: list[str] = []
        while idx36 < len(lines_36) and not lines_36[idx36].startswith("START ") and lines_36[idx36] != "ALLDONE":
            body.append(lines_36[idx36])
            idx36 += 1
        # Interrupted attempt: strictly 4 lines (aborted message + real/user/sys), no result or EXIT
        if (
            len(body) == 4
            and body[0] == "time: command terminated abnormally"
            and re.fullmatch(r"real [0-9.]+", body[1])
            and re.fullmatch(r"user [0-9.]+", body[2])
            and re.fullmatch(r"sys [0-9.]+", body[3])
        ):
            continue
        # Completed attempt: strictly 5 lines (result + real/user/sys + EXIT)
        if not (
            len(body) == 5
            and re.fullmatch(r"real [0-9.]+", body[1])
            and re.fullmatch(r"user [0-9.]+", body[2])
            and re.fullmatch(r"sys [0-9.]+", body[3])
        ):
            cov_ok_36 = False
            continue
        m_res = re.fullmatch(
            r"a=(\d+) range=\[(\d+),(\d+)\) maxdescent=(\d+) at n=(\d+) peakbits=(\d+) at n=(\d+) gmp=(\d+)",
            body[0],
        )
        m_ex = re.fullmatch(r"EXIT (\d+)", body[4])
        if not (m_res and m_ex):
            cov_ok_36 = False
            continue
        r_a = int(m_res.group(1))
        rlo, rhi = int(m_res.group(2)), int(m_res.group(3))
        d_val, n_val = int(m_res.group(4)), int(m_res.group(5))
        pb_val, pbn_val = int(m_res.group(6)), int(m_res.group(7))
        gmp_val, ex_val = int(m_res.group(8)), int(m_ex.group(1))
        first_odd = lo | 1  # first odd integer >= lo
        # Bind EVERY completed result strictly to its own START header and reject duplicates BEFORE interval selection
        blk_key = (a_val, lo, hi)
        if r_a != a_val or ex_val != 0 or rlo != first_odd or rhi != hi or blk_key in seen_completed_36:
            cov_ok_36 = False
            continue
        seen_completed_36.add(blk_key)
        if a_val == 3 and lo < (1 << 35) and hi > (1 << 35):
            cov_ok_36 = False
        if a_val == 3 and lo >= (1 << 35):
            if lo in ext_oct or gmp_val != 0 or hi > (1 << 36):
                cov_ok_36 = False
            else:
                ext_oct[lo] = (hi, rlo, d_val, n_val, pb_val, pbn_val)
    if idx36 != len(lines_36) - 1 or lines_36[idx36] != "ALLDONE":
        cov_ok_36 = False
    cur36 = 1 << 35
    visited_36 = 0
    max_d36, max_d36_n, max_pb36 = 0, 0, 0
    for lo_k, (hi, rlo, d_val, n_val, pb_val, pb_n_val) in sorted(ext_oct.items()):
        if lo_k != cur36 or hi <= lo_k:
            cov_ok_36 = False
            break
        if not (rlo <= n_val < hi and (n_val & 1) == 1 and rlo <= pb_n_val < hi and (pb_n_val & 1) == 1):
            cov_ok_36 = False
        else:
            td, _, _ = descent_stats(n_val)
            _, _, pbd = descent_stats(pb_n_val)
            if td != d_val or pbd != pb_val:
                cov_ok_36 = False
        if d_val > max_d36:
            max_d36, max_d36_n = d_val, n_val
        if pb_val > max_pb36:
            max_pb36 = pb_val
        visited_36 += 1
        cur36 = hi
    cov_ok_36 = cov_ok_36 and cur36 == (1 << 36) and visited_36 == len(ext_oct) == 8
    e.check(
        "ext_sweep_2e35_to_2e36_log_and_live",
        cov_ok_36 and max_d36 == 247 and max_d36_n == 46081332561 and max_pb36 == 72,
    )
    e.emit("ext_desc_2e36", max_d36, note="Most steps until an orbit first falls below its start, over the odd starts in [2^35, 2^36) (archived log; the recorded start is replayed here)")
    e.emit("ext_desc_2e36_n", max_d36_n, note="Odd start with the longest first descent in [2^35, 2^36)")
    e.emit("ext_peakbits_2e36", max_pb36, note="Largest peak bit length observed on [2^35, 2^36)")

    # 3. Third-program 10^6 and 10^8 sweeps + live witness replay (single exact summary row each)
    lines_1e6 = [ln.strip() for ln in (data_dir / "sweep_a3_1e6.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    lines_1e8 = [ln.strip() for ln in (data_dir / "sweep_a3_1e8.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    m6 = (
        re.fullmatch(
            r"a=3 N=1000000 ends_at_1or2=0 ends_main=1000000 longest=(\d+) at n=(\d+) max\(peak/n\)=([0-9.e+-]+) at n=(\d+) fallback=0",
            lines_1e6[0],
        )
        if len(lines_1e6) == 1
        else None
    )
    m8 = (
        re.fullmatch(
            r"a=3 N=100000000 ends_at_1or2=0 ends_main=100000000 longest=(\d+) at n=(\d+) max\(peak/n\)=([0-9.e+-]+) at n=(\d+) fallback=0",
            lines_1e8[0],
        )
        if len(lines_1e8) == 1
        else None
    )
    ok_1e8 = bool(m6 and m8)
    ent_1e6 = int(m6.group(1)) if m6 else 0
    ent_1e6_n = int(m6.group(2)) if m6 else 0
    a10_ratio_s = m6.group(3) if m6 else ""
    a10_n = int(m6.group(4)) if m6 else 0
    ent_1e8 = int(m8.group(1)) if m8 else 0
    ent_1e8_n = int(m8.group(2)) if m8 else 0
    a14_ratio_s = m8.group(3) if m8 else ""
    a14_n = int(m8.group(4)) if m8 else 0
    live_ent_1e6 = len(orbit(ent_1e6_n, stop=LOOP_SET)) - 1 if 1 <= ent_1e6_n <= 1_000_000 else 0
    live_a10_ratio = (max(orbit(a10_n, stop=frozenset({3}))) / a10_n) if 1 <= a10_n <= 1_000_000 else 0.0
    live_ent_1e8 = len(orbit(ent_1e8_n, stop=LOOP_SET)) - 1 if 1 <= ent_1e8_n <= 100_000_000 else 0
    live_a14_orb = orbit(a14_n, stop=frozenset({3})) if 1 <= a14_n <= 100_000_000 else [0]
    live_a14_ratio = (max(live_a14_orb) / a14_n) if 1 <= a14_n <= 100_000_000 else 0.0
    live_a14_ratio_e8 = live_a14_ratio / 1e8
    e.check(
        "ext_sweep_1e8_log_and_live",
        ok_1e8
        and 1 <= ent_1e6_n <= 1_000_000
        and 1 <= a10_n <= 1_000_000
        and 1 <= ent_1e8_n <= 100_000_000
        and 1 <= a14_n <= 100_000_000
        and live_ent_1e6 == ent_1e6 == 157
        and ent_1e6_n == 764837
        and a10_n == (4**10 - 1) // 3
        and a10_ratio_s == f"{live_a10_ratio:.3e}"
        and live_ent_1e8 == ent_1e8 == 236
        and ent_1e8_n == 98193693
        and a14_n == (4**14 - 1) // 3
        and a14_ratio_s == f"{live_a14_ratio:.3e}"
        and f"{live_a14_ratio_e8:.2f}" == "6.06",
    )
    e.emit("ext_entry_1e8", live_ent_1e8, note="Longest loop-entry step count through 10^8 (archived sweep + live replay)")
    e.emit("ext_entry_1e8_n", ent_1e8_n, note="Start achieving longest loop entry through 10^8")
    e.emit("ext_ratio_a14", f"{live_a14_ratio_e8:.2f}", tex=f"{live_a14_ratio_e8:.2f}", note="Peak-to-start ratio (x 10^8) at A_14 through 10^8")

    # 4. Exact 2-adic cycle exclusion 1 <= L <= 24 (all shards, Burnside match, 0 undecided)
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
    l24_ranges: list[tuple[int, int]] = []
    cyc_ok = True
    maxcols_all = 0
    for fn in cyc_files:
        pending_witnesses: dict[int, int] = {}
        for raw_line in (data_dir / fn).read_text(encoding="utf-8").splitlines():
            line = raw_line.strip()
            if not line:
                continue
            m_int = re.fullmatch(r"L=(\d+) integer p=([01]+) x0=(\d+) cols=(\d+)", line)
            if m_int:
                L_i, pat_s, x0_i = int(m_int.group(1)), m_int.group(2), int(m_int.group(3))
                if L_i % 2 != 0 or x0_i != 3 or pat_s != ("10" * (L_i // 2)):
                    cyc_ok = False
                pending_witnesses[L_i] = pending_witnesses.get(L_i, 0) + 1
                continue
            m_sum = re.fullmatch(
                r"L=(\d+)(?: range=\[([0-9a-f]+),([0-9a-f]+)\))? necklaces\(nonzero\)=(\d+) integer=(\d+) undecided=(\d+) maxcols=(\d+) at p=[0-9a-f]+",
                line,
            )
            if m_sum:
                L_i = int(m_sum.group(1))
                int_cnt = int(m_sum.group(5))
                if pending_witnesses.pop(L_i, 0) != int_cnt:
                    cyc_ok = False
                rec = by_L.setdefault(L_i, {"necklaces": 0, "integer": 0, "undecided": 0})
                rec["necklaces"] += int(m_sum.group(4))
                rec["integer"] += int_cnt
                rec["undecided"] += int(m_sum.group(6))
                mc = int(m_sum.group(7))
                if mc > maxcols_all:
                    maxcols_all = mc
                if L_i == 24 and m_sum.group(2) and m_sum.group(3):
                    l24_ranges.append((int(m_sum.group(2), 16), int(m_sum.group(3), 16)))
                continue
            cyc_ok = False
        if pending_witnesses:
            cyc_ok = False
    # Check contiguous L=24 hex shards [0x1, 0x1000000) with strictly advancing endpoints
    l24_ranges.sort()
    shard_cur = 1
    for slo, shi in l24_ranges:
        if slo != shard_cur or shi <= slo:
            cyc_ok = False
        shard_cur = shi
    if shard_cur != (1 << 24):
        cyc_ok = False
    for L_i in range(1, 25):
        rec = by_L.get(L_i)
        if not rec or rec["necklaces"] != nonzero_binary_necklaces(L_i):
            cyc_ok = False
        if rec["undecided"] != 0 or rec["integer"] != (1 if L_i % 2 == 0 else 0):
            cyc_ok = False
    n23 = nonzero_binary_necklaces(23)
    n24 = nonzero_binary_necklaces(24)
    # Also cross-check independent L=23 shard log (cycles_L23.txt) via total block parser + exact partition
    c23_lines = [ln.strip() for ln in (data_dir / "cycles_L23.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    c23_s1: dict[int, tuple[int, int, int]] = {}
    c23_s2: dict[int, int] = {}
    c23_seen: set[tuple[int, int]] = set()
    c23_ok = True
    i23 = 0
    while i23 < len(c23_lines) and c23_lines[i23] != "ALLDONE":
        m_st23 = re.fullmatch(r"START \S+ s=(\d+) L=23 v=\[(\d+),(\d+)\)", c23_lines[i23])
        if not m_st23:
            c23_ok = False
            break
        s_val, vlo, vhi = int(m_st23.group(1)), int(m_st23.group(2)), int(m_st23.group(3))
        if s_val not in (1, 2) or vhi <= vlo or (s_val, vlo) in c23_seen:
            c23_ok = False
        c23_seen.add((s_val, vlo))
        i23 += 1
        b23: list[str] = []
        while i23 < len(c23_lines) and not c23_lines[i23].startswith("START ") and c23_lines[i23] != "ALLDONE":
            b23.append(c23_lines[i23])
            i23 += 1
        if len(b23) < 5 or b23[-1] != "EXIT 0" or not (
            re.fullmatch(r"real [0-9.]+", b23[-4])
            and re.fullmatch(r"user [0-9.]+", b23[-3])
            and re.fullmatch(r"sys [0-9.]+", b23[-2])
        ):
            c23_ok = False
            continue
        m_sum23 = re.fullmatch(
            rf"L=23 vrange=\[{vlo},{vhi}\) necklaces=(\d+) integer=(\d+) maxcols=(\d+) at pattern=0x[0-9a-f]+",
            b23[-5],
        )
        if not m_sum23:
            c23_ok = False
            continue
        n_cnt, i_cnt = int(m_sum23.group(1)), int(m_sum23.group(2))
        prefix_lines = b23[:-5]
        # Only permitted witness lines before summary (rejects stray/contradictory lines such as EXIT 1)
        for pln in prefix_lines:
            if not re.fullmatch(r"L=23 pattern\(LSB=p0\)=[01]{23} x0=\d+ \(mu=\d+\)", pln):
                c23_ok = False
        has_zero = vlo <= 0 < vhi
        if s_val == 1:
            # At s=1, L=23 only pattern 0 yields an integer solution; nonzero shards must report integer=0
            expected_i = 1 if has_zero else 0
            if prefix_lines or i_cnt != expected_i or vlo in c23_s1:
                c23_ok = False
            else:
                c23_s1[vlo] = (vhi, n_cnt, i_cnt)
        else:
            expected_wit = i_cnt - (1 if has_zero else 0)
            if len(prefix_lines) != expected_wit or vlo in c23_s2:
                c23_ok = False
            else:
                c23_s2[vlo] = vhi
    if i23 != len(c23_lines) - 1 or c23_lines[i23] != "ALLDONE":
        c23_ok = False
    c23_cur, c23_vis, c23_n_sum, c23_i_sum = 0, 0, 0, 0
    for vlo_k, (vhi, n_cnt, i_cnt) in sorted(c23_s1.items()):
        if vlo_k != c23_cur or vhi <= vlo_k:
            c23_ok = False
            break
        c23_n_sum += n_cnt
        c23_i_sum += i_cnt
        c23_vis += 1
        c23_cur = vhi
    c23_s2_cur, c23_s2_vis = 0, 0
    for vlo_k, vhi in sorted(c23_s2.items()):
        if vlo_k != c23_s2_cur or vhi <= vlo_k:
            c23_ok = False
            break
        c23_s2_vis += 1
        c23_s2_cur = vhi
    c23_ok = (
        c23_ok
        and c23_vis == len(c23_s1) == 4
        and c23_cur == (1 << 23)
        and c23_s2_vis == len(c23_s2) == 4
        and c23_s2_cur == (1 << 23)
        and (c23_n_sum - 1) == n23
        and c23_i_sum == 1
    )
    e.check("ext_cycles_le24_all_shards_burnside", cyc_ok and c23_ok and n23 == 364723 and n24 == 699251)
    e.emit("ext_necklaces_23", n23, note="Exact nonzero binary necklaces at L = 23 (Burnside + archived shard log)")
    e.emit("ext_necklaces_24", n24, note="Exact nonzero binary necklaces at L = 24 (Burnside + archived shard logs)")
    e.emit("ext_maxcols_l24", maxcols_all, note="Maximum columns checked for a single necklace at L <= 24")

    # 5. Stress tests: 2,367 cycle shadows (truncation depth 2,048), 4,648 special starts, 262,144-bit start
    sh_bits = []
    sh_labels = []
    sh_ok = True
    for line in (data_dir / "shadow_a3_K2048.txt").read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        m_sh = re.fullmatch(r"(\S+)\s+bits=(\d+) steps=\d+ peakbits=\d+ ratio=[0-9.]+ end=(\d+)", line.strip())
        if not m_sh or int(m_sh.group(3)) not in LOOP_SET:
            sh_ok = False
            continue
        sh_labels.append(m_sh.group(1))
        sh_bits.append(int(m_sh.group(2)))
    sh_exact_2048 = sum(1 for x in sh_bits if x == 2048)
    sp_bits = []
    sp_labels = []
    sp_ok = True
    for line in (data_dir / "special_a3.txt").read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        m_sp = re.fullmatch(r"(\S+)\s+bits=(\d+) steps=\d+ peakbits=\d+ ratio=[0-9.]+ end=(\d+)", line.strip())
        if not m_sp or int(m_sp.group(3)) not in LOOP_SET:
            sp_ok = False
            continue
        sp_labels.append(m_sp.group(1))
        sp_bits.append(int(m_sp.group(2)))
    r262_lines = [ln.strip() for ln in (data_dir / "rand262144_a3.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    r262_ok = len(r262_lines) == 1
    if r262_ok:
        m_r262 = re.fullmatch(
            r"rand262144_\d+ bits=(\d+) steps=\d+ peakbits=\d+ ratio=[0-9.]+ end=(\d+)",
            r262_lines[0],
        )
        r262_ok = bool(m_r262 and int(m_r262.group(1)) == 262144 and int(m_r262.group(2)) in LOOP_SET)
    e.check(
        "ext_stress_shadows_special_huge",
        sh_ok and sp_ok and r262_ok
        and len(sh_bits) == 2367
        and len(set(sh_labels)) == 2367
        and min(sh_bits) == 2
        and max(sh_bits) == 3072
        and sh_exact_2048 == 383
        and len(sp_bits) == 4648
        and len(set(sp_labels)) == 4648
        and max(sp_bits) == 8478,
    )
    e.emit("ext_shadow_count", len(sh_bits), note="Cycle-shadow starts tested at truncation depth 2,048")
    e.emit("ext_shadow_max_bits", max(sh_bits), note="Maximum start bit length among the 2,367 cycle-shadow starts")
    e.emit("ext_shadow_exact_2048", sh_exact_2048, note="Cycle-shadow starts with exact bit length 2,048")
    e.emit("ext_special_count", len(sp_bits), note="Special algebraic starts tested")
    e.emit("ext_special_max_bits", max(sp_bits), note="Maximum start bit length among the 4,648 special algebraic starts")

    # 6. 16,384-bit and 4,096-bit drift logs + slow-family post-peak drifts (strict unique-identity parsing)
    p2_lines = [ln.strip() for ln in (data_dir / "phase2.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    p2_by_id: dict[int, tuple[float, float]] = {}
    p2_sums: list[tuple[str, str, str, str]] = []
    p2_ok = True
    for ln in p2_lines:
        if not ln.startswith("a=3 "):
            continue
        m_orb = re.fullmatch(
            r"a=3 orbit (\d+): phase-1 drift ([+-][0-9.]+) bits/step; phase-2 drift ([+-][0-9.]+); ones density at step \d+: [0-9.]+, in phase 2: [0-9.]+",
            ln,
        )
        if m_orb:
            oid = int(m_orb.group(1))
            if oid in p2_by_id:
                p2_ok = False
            p2_by_id[oid] = (float(m_orb.group(2)), float(m_orb.group(3)))
            continue
        m_sum = re.fullmatch(
            r"a=3 phase-1 drift ([+-][0-9.]+) \+- ([0-9.]+) \(SE\) bits/step; phase-2 drift ([+-][0-9.]+) \+- ([0-9.]+)",
            ln,
        )
        if m_sum:
            p2_sums.append((m_sum.group(1), m_sum.group(2), m_sum.group(3), m_sum.group(4)))
            continue
        p2_ok = False
    p2_pairs = [p2_by_id[i] for i in sorted(p2_by_id)]
    n_16k = len(p2_pairs)
    m1_16k = sum(x for x, _ in p2_pairs) / n_16k
    m2_16k = sum(y for _, y in p2_pairs) / n_16k
    se1_16k = math.sqrt(sum((x - m1_16k) ** 2 for x, _ in p2_pairs) / (n_16k - 1) / n_16k)
    se2_16k = math.sqrt(sum((y - m2_16k) ** 2 for _, y in p2_pairs) / (n_16k - 1) / n_16k)
    p2_ok = (
        p2_ok
        and set(p2_by_id) == set(range(8))
        and len(p2_sums) == 1
        and p2_sums[0] == (f"{m1_16k:+.4f}", f"{se1_16k:.4f}", f"{m2_16k:+.4f}", f"{se2_16k:.4f}")
    )

    rr_lines = [ln.strip() for ln in (data_dir / "phase_rr_a3.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    rr_by_id: dict[int, tuple[float, float]] = {}
    rr_ok = True
    for ln in rr_lines:
        m_rr = re.fullmatch(
            r"a=3 b=4096 #(\d+) steps=\d+ \([0-9.]+ b\) peak=\d+ bits \([0-9.]+ b\) at step \d+ \([0-9.]+ b\) drift\[0,1\.4b\)=([+-][0-9.]+) drift\[1\.8b,end\)=([+-][0-9.]+)",
            ln,
        )
        if not m_rr or int(m_rr.group(1)) in rr_by_id:
            rr_ok = False
            continue
        rr_by_id[int(m_rr.group(1))] = (float(m_rr.group(2)), float(m_rr.group(3)))
    rr_pairs = [rr_by_id[i] for i in sorted(rr_by_id)]
    rr_p1_lo, rr_p1_hi = min(x for x, _ in rr_pairs), max(x for x, _ in rr_pairs)
    rr_p2_lo, rr_p2_hi = min(y for _, y in rr_pairs), max(y for _, y in rr_pairs)

    sf_lines = [ln.strip() for ln in (data_dir / "slowfam_a3.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    sf_map: dict[tuple[int, int], float] = {}
    sf_ok = True
    for ln in sf_lines:
        m_sf = re.fullmatch(
            r"a=3 K=(\d+) 1\^(\d+),0\s+steps=\d+ \([0-9.]+/bit\) peak=[0-9.]+ b at step \d+ \([0-9.]+ b\) post-peak drift ([+-][0-9.]+)",
            ln,
        )
        if not m_sf:
            sf_ok = False
            continue
        key = (int(m_sf.group(1)), int(m_sf.group(2)))
        if key in sf_map:
            sf_ok = False
        sf_map[key] = float(m_sf.group(3))
    s19 = [sf_map[(K, 9)] for K in (1024, 4096, 16384) if (K, 9) in sf_map]
    s13 = [sf_map[(K, 3)] for K in (1024, 4096, 16384) if (K, 3) in sf_map]
    e.check(
        "ext_drift_16k_4k_slowfam",
        p2_ok
        and rr_ok
        and sf_ok
        and set(rr_by_id) == set(range(4))
        and len(sf_map) == 45
        and len(s19) == 3
        and len(s13) == 3
        and f"{m1_16k:+.4f}" == "+0.0038"
        and f"{se1_16k:.4f}" == "0.0019"
        and f"{m2_16k:+.4f}" == "-0.3990"
        and f"{se2_16k:.4f}" == "0.0027",
    )
    e.emit("ext_16k_p1_mean", f"{m1_16k:+.4f}", tex=f"{m1_16k:+.4f}", note="Mean Phase-1 drift over 8 random 16,384-bit starts")
    e.emit("ext_16k_p1_se", f"{se1_16k:.4f}", tex=f"{se1_16k:.4f}", note="Standard error of Phase-1 drift over 8 random 16,384-bit starts")
    e.emit("ext_16k_p2_mean", f"{m2_16k:+.4f}", tex=f"{m2_16k:+.4f}", note="Mean Phase-2 drift over 8 random 16,384-bit starts")
    e.emit("ext_16k_p2_se", f"{se2_16k:.4f}", tex=f"{se2_16k:.4f}", note="Standard error of Phase-2 drift over 8 random 16,384-bit starts")
    e.emit("ext_4k_p1_lo", f"{rr_p1_lo:+.4f}", tex=f"{rr_p1_lo:+.4f}", note="Min Phase-1 drift over 4 random 4,096-bit starts")
    e.emit("ext_4k_p1_hi", f"{rr_p1_hi:+.4f}", tex=f"{rr_p1_hi:+.4f}", note="Max Phase-1 drift over 4 random 4,096-bit starts")
    e.emit("ext_4k_p2_lo", f"{rr_p2_lo:+.4f}", tex=f"{rr_p2_lo:+.4f}", note="Min Phase-2 drift over 4 random 4,096-bit starts")
    e.emit("ext_4k_p2_hi", f"{rr_p2_hi:+.4f}", tex=f"{rr_p2_hi:+.4f}", note="Max Phase-2 drift over 4 random 4,096-bit starts")
    e.emit("ext_slow19_lo", f"{min(s19):+.4f}", tex=f"{min(s19):+.4f}", note="Steepest post-peak drift for 1^9 0 shadow across K=1024,4096,16384")
    e.emit("ext_slow19_hi", f"{max(s19):+.4f}", tex=f"{max(s19):+.4f}", note="Shallowest post-peak drift for 1^9 0 shadow across K=1024,4096,16384")
    e.emit("ext_slow13_lo", f"{min(s13):+.4f}", tex=f"{min(s13):+.4f}", note="Steepest post-peak drift for 1^3 0 shadow across K=1024,4096,16384")
    e.emit("ext_slow13_hi", f"{max(s13):+.4f}", tex=f"{max(s13):+.4f}", note="Shallowest post-peak drift for 1^3 0 shadow across K=1024,4096,16384")


def main() -> int:
    e = GroupedEmitter()
    check_examples_and_identities(e)
    check_companion_theorems(e)
    check_local_sweep(e)
    check_short_cycles(e)
    check_two_phase_drift(e)
    check_section1_box_and_mutations(e)
    check_archived_external_logs(e)
    e.save()
    print(f"XOR Collatz compute.py: {len(e.values)} values, {len(e.tables)} tables, {len(e.checks)} checks")
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
