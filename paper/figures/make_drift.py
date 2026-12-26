#!/usr/bin/env python3
"""Generate Figure 2: Two-phase drift comparing XOR Collatz vs classical Collatz.

2-panel wide figure (7.40 in x 2.85 in at 300 DPI) using four random 2,048-bit starts
(seed 20261119), computing all printed annotations directly from the simulated trajectories.
"""

import argparse
import os
import random

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#D49B1A"
CORAL = "#A62626"
TINT = "#EDF3F7"
RULE = "#A6BCCB"
INK = "#1A1A1A"
MUTED = "#4A5568"
WHITE = "#FFFFFF"


def xor_step(n: int) -> int:
    return (n >> 1) if (n & 1) == 0 else ((3 * n + 1) ^ (2 * n))


def collatz_step(n: int) -> int:
    return (n >> 1) if (n & 1) == 0 else (3 * n + 1)


def trace_orbit(n: int, rule, floor: int = 64):
    lengths = [n.bit_length()]
    odd = []
    while n.bit_length() > floor:
        odd.append(n & 1)
        n = rule(n)
        lengths.append(n.bit_length())
    return lengths, odd


def main(argv=None):
    parser = argparse.ArgumentParser(description="Generate Figure 3 (two-phase drift).")
    parser.add_argument("-o", "--out", default=None, help="Output PNG path.")
    args = parser.parse_args(argv)

    b = 2048
    window = 256
    rng = random.Random(20261119)
    starts = [rng.getrandbits(b) | (1 << (b - 1)) for _ in range(4)]

    xor_runs = [trace_orbit(s, xor_step) for s in starts]
    col_runs = [trace_orbit(s, collatz_step) for s in starts]

    def phase_means(runs):
        p1_end = int(1.4 * b)
        p2_start = int(1.8 * b)
        floor = b // 4
        d1s, q1s, d2s, q2s = [], [], [], []
        for lengths, odd in runs:
            d1s.append((lengths[p1_end] - lengths[0]) / p1_end)
            q1s.append(sum(odd[:p1_end]) / p1_end)
            p2_end = next(
                (i for i, x in enumerate(lengths) if i > p2_start and x < floor),
                len(lengths) - 1,
            )
            n2 = p2_end - p2_start
            d2s.append((lengths[p2_end] - lengths[p2_start]) / n2)
            q2s.append(sum(odd[p2_start:p2_end]) / n2)
        k = len(runs)
        return sum(d1s) / k, sum(q1s) / k, sum(d2s) / k, sum(q2s) / k

    xor_d1, xor_q1, xor_d2, xor_q2 = phase_means(xor_runs)
    col_d1, col_q1, col_d2, col_q2 = phase_means(col_runs)

    def fmt_signed(v: float) -> str:
        return f"+{v:.4f}" if v >= 0 else f"\u2212{abs(v):.4f}"

    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "axes.edgecolor": RULE,
        "axes.linewidth": 0.75,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.40, 2.85), dpi=300, facecolor=WHITE)
    fig.subplots_adjust(left=0.075, right=0.985, top=0.87, bottom=0.17, wspace=0.26)

    # Panel A: bit-length trajectories
    ax1.axvspan(0, 1.4, color=TINT, alpha=0.95, lw=0, zorder=0)
    ax1.axvline(1.4, color=RULE, ls="--", lw=0.8, zorder=1)
    ax1.axvline(1.8, color=RULE, ls=":", lw=0.8, zorder=1)
    for i, (lengths, _) in enumerate(col_runs):
        xs = [k / b for k in range(len(lengths))]
        ax1.plot(xs, [x / b for x in lengths], color=GOLD, lw=0.95, alpha=0.85,
                 label="Classical Collatz" if i == 0 else None, zorder=2)
    for i, (lengths, _) in enumerate(xor_runs):
        xs = [k / b for k in range(len(lengths))]
        ax1.plot(xs, [x / b for x in lengths], color=NAVY, lw=1.15, alpha=0.92,
                 label="XOR Collatz" if i == 0 else None, zorder=3)

    ax1.set_xlim(0, 7.6)
    ax1.set_ylim(0, 1.12)
    ax1.set_xlabel("plain steps / b  (b = 2,048 bits)", fontsize=7.6, color=INK)
    ax1.set_ylabel("normalized bit length  \u2113(T\u1d57(n)) / b", fontsize=7.6, color=INK)
    ax1.set_title("A. Normalized bit length across both phases", fontsize=8.2,
                  fontweight="bold", color=DARK_NAVY, loc="left", pad=6)
    ax1.tick_params(labelsize=7.2, colors=INK)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(fontsize=7.2, frameon=False, loc="upper right")

    y_xor_275 = sum(lengths[int(2.75 * b)] / b for lengths, _ in xor_runs) / len(xor_runs)
    y_col_550 = sum(lengths[int(5.50 * b)] / b for lengths, _ in col_runs) / len(col_runs)

    ax1.text(0.70, 0.14, f"Phase 1\n(start bits)\n{fmt_signed(xor_d1)}", fontsize=6.4,
             color=DARK_NAVY, ha="center", va="bottom", fontweight="bold")
    ax1.annotate(f"Phase 2 (XOR):\n{fmt_signed(xor_d2)} bits/step", xy=(2.75, y_xor_275), xytext=(4.05, 0.62),
                 fontsize=6.9, color=NAVY, fontweight="bold",
                 arrowprops=dict(arrowstyle="-|>", color=NAVY, lw=0.85),
                 ha="left", va="center")
    ax1.annotate(f"Collatz:\n{fmt_signed(col_d2)} bits/step", xy=(5.50, y_col_550), xytext=(7.42, 0.43),
                 fontsize=6.8, color="#8A630A", fontweight="bold",
                 arrowprops=dict(arrowstyle="-|>", color="#8A630A", lw=0.85),
                 ha="right", va="center")

    # Panel B: odd-step share q in 256-step windows
    ax2.axvspan(0, 1.4, color=TINT, alpha=0.95, lw=0, zorder=0)
    ax2.axvline(1.4, color=RULE, ls="--", lw=0.8, zorder=1)
    ax2.axvline(1.8, color=RULE, ls=":", lw=0.8, zorder=1)
    for i, (_, odd) in enumerate(col_runs):
        ys = [sum(odd[j:j + window]) / window for j in range(0, len(odd) - window + 1, window)]
        xs = [(k + 0.5) * window / b for k in range(len(ys))]
        ax2.plot(xs, ys, color=GOLD, lw=0.9, alpha=0.82,
                 label="Classical Collatz" if i == 0 else None, zorder=2)
    for i, (_, odd) in enumerate(xor_runs):
        ys = [sum(odd[j:j + window]) / window for j in range(0, len(odd) - window + 1, window)]
        xs = [(k + 0.5) * window / b for k in range(len(ys))]
        ax2.plot(xs, ys, color=NAVY, lw=1.1, alpha=0.92,
                 label="XOR Collatz" if i == 0 else None, zorder=3)

    ax2.axhline(1 / 3, color=DARK_NAVY, ls=":", lw=0.85, zorder=1)
    ax2.axhline(0.2, color=CORAL, ls=":", lw=0.85, zorder=1)
    ax2.set_xlim(0, 7.6)
    ax2.set_ylim(0.11, 0.45)
    ax2.set_yticks([0.15, 0.20, 0.25, 0.30, 1 / 3, 0.40])
    ax2.set_yticklabels(["0.15", "0.20", "0.25", "0.30", "1/3", "0.40"])
    ax2.set_xlabel("plain steps / b  (256-step windows)", fontsize=7.6, color=INK)
    ax2.set_ylabel("odd-step share q", fontsize=7.6, color=INK)
    ax2.set_title("B. Odd-step share q (XOR 11-regime: 3q \u2212 1)", fontsize=7.8,
                  fontweight="bold", color=DARK_NAVY, loc="left", pad=6)
    ax2.tick_params(labelsize=7.2, colors=INK)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    ax2.text(4.80, 0.382,
             f"q = 1/3: XOR neutral (3q \u2212 1 = 0)\nPhase 1: XOR {xor_q1:.4f}; Collatz {col_q1:.4f}",
             fontsize=6.2, color=DARK_NAVY, ha="center", va="bottom")
    ax2.text(5.75, 0.132,
             f"Phase 2 (carry bits):\nq = {xor_q2:.4f} (\u2248 1/5)\n{fmt_signed(xor_d2)} bits/step",
             fontsize=6.5, color=CORAL, ha="center", va="bottom", fontweight="bold")

    here = os.path.dirname(os.path.abspath(__file__))
    out_png = args.out or os.path.join(here, "two_phase_drift.png")
    fig.savefig(out_png, dpi=300, facecolor=WHITE)
    plt.close(fig)

    out_log = os.path.splitext(out_png)[0] + ".out"
    with open(out_log, "w", encoding="utf-8") as fh:
        fh.write("two_phase_drift.png generated: 7.40in x 2.85in at 300 DPI\n")
        fh.write("4 random 2,048-bit starts (seed 20261119), 256-step odd-share windows\n")
        fh.write(f"XOR: phase-1 {xor_d1:+.4f} (q={xor_q1:.4f}), phase-2 {xor_d2:+.4f} (q={xor_q2:.4f})\n")
        fh.write(f"Collatz: phase-1 {col_d1:+.4f} (q={col_q1:.4f}), phase-2 {col_d2:+.4f} (q={col_q2:.4f})\n")
    print("Wrote two_phase_drift.png and two_phase_drift.out")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
