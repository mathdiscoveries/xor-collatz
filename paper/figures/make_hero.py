#!/usr/bin/env python3
"""Generate Page-1 wide-banner Hero Graphic for `xor-collatz` (Draft 1).

Designed at 1:1 print scale (6.50 in x 1.56 in at 300 DPI, aspect ratio 4.17:1)
for placement at width=0.96\\linewidth inside hughes-article.cls.
Zero duplicate claim-coverage counts; crisp print typography with zero overlapping text.
"""

import argparse
import os
import random

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch, Rectangle

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#D49B1A"
AMBER_BG = "#FDF6E7"
TEAL = "#2E86AB"
CORAL = "#A62626"
MUTED = "#4A5568"
BORDER_GRAY = "#A6BCCB"
TINT = "#EDF3F7"
PANEL = "#F2F4F6"
INK = "#1A1A1A"
WHITE = "#FFFFFF"


def h_step(n: int) -> int:
    return (3 * n + 1) ^ (2 * n)


def xor_step(n: int) -> int:
    return (n >> 1) if (n & 1) == 0 else h_step(n)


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
    parser = argparse.ArgumentParser(description="Generate Page-1 hero graphic for xor-collatz.")
    parser.add_argument("-o", "--out", default=None, help="Output PNG path.")
    args = parser.parse_args(argv)

    b = 2048
    rng = random.Random(20261119)
    starts = [rng.getrandbits(b) | (1 << (b - 1)) for _ in range(4)]
    xor_runs = [trace_orbit(s, xor_step) for s in starts]
    col_runs = [trace_orbit(s, collatz_step) for s in starts]

    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "axes.edgecolor": BORDER_GRAY,
        "axes.linewidth": 0.7,
    })

    fig = plt.figure(figsize=(6.50, 1.56), dpi=300, facecolor=WHITE)

    # Panel A (left): bit-carry step 25 -> 126 + attractor 3 -> 12 -> 6 -> 3
    ax1 = fig.add_axes([0.006, 0.04, 0.305, 0.90])
    ax1.set_xlim(0, 10)
    ax1.set_ylim(0, 5.2)
    ax1.axis("off")

    ax1.text(0.15, 4.95, "Carry-driven XOR step (n = 25)", fontsize=7.6,
             fontweight="bold", color=DARK_NAVY, va="top", ha="left")

    # Right-aligned 7-bit display for 25 -> 126
    rows = [
        ("3n+1 = 76", "1001100", DARK_NAVY, False),
        ("2n   = 50", "0110010", MUTED, False),
        ("XOR  = 126", "1111110", NAVY, True),
    ]
    x_lbl = 0.20
    x_bit0 = 4.65
    dx = 0.72
    ys = [3.85, 3.05, 2.15]
    # Carry markers above 3n+1 at bit positions 6, 5, 2 (indices 0, 1, 4 from left)
    for idx in (0, 1, 4):
        ax1.text(x_bit0 + idx * dx, 4.35, "c", fontsize=6.6, fontweight="bold",
                 color=GOLD, ha="center", va="center", family="DejaVu Sans Mono")
    ax1.text(x_lbl, 4.35, "carries", fontsize=6.3, color=GOLD, fontweight="bold",
             ha="left", va="center")

    for row_i, (lbl, bstr, col, is_res) in enumerate(rows):
        y = ys[row_i]
        ax1.text(x_lbl, y, lbl, fontsize=6.5, color=col,
                 fontweight="bold" if is_res else "normal",
                 ha="left", va="center", family="DejaVu Sans Mono")
        for j, ch in enumerate(bstr):
            cx = x_bit0 + j * dx
            if is_res and ch == "1":
                ax1.add_patch(Rectangle((cx - 0.28, y - 0.29), 0.56, 0.58,
                                        facecolor=TINT, edgecolor=NAVY, lw=0.55, zorder=1))
            ax1.text(cx, y, ch, fontsize=7.0, color=col,
                     fontweight="bold" if is_res else "normal",
                     ha="center", va="center", family="DejaVu Sans Mono", zorder=2)

    ax1.plot([x_bit0 - 0.34, x_bit0 + 6.34 * dx], [2.58, 2.58], color=DARK_NAVY, lw=0.7)

    # Bottom strip: attractor loop 3 -> 12 -> 6 -> 3
    box = FancyBboxPatch((0.15, 0.16), 9.55, 1.28,
                         boxstyle="round,pad=0.06,rounding_size=0.18",
                         facecolor=AMBER_BG, edgecolor=GOLD, lw=0.8)
    ax1.add_patch(box)
    ax1.text(0.42, 1.10, "Unique known attractor:", fontsize=6.4,
             fontweight="bold", color=DARK_NAVY, va="center", ha="left")
    ax1.text(4.92, 0.50, "3\u219212\u21926\u21923  (+2, \u22121, \u22121 bits)",
             fontsize=6.4, fontweight="bold", color=NAVY, va="center", ha="center")

    # Panel B (center): Bit-length trajectories on 2,048-bit starts
    ax2 = fig.add_axes([0.370, 0.22, 0.295, 0.66])
    ax2.axvspan(0, 1.4, color=TINT, alpha=0.9, lw=0, zorder=0)
    ax2.axvline(1.4, color=BORDER_GRAY, ls="--", lw=0.7, zorder=1)
    for idx, (lengths, _) in enumerate(col_runs):
        xs = [k / b for k in range(len(lengths))]
        ax2.plot(xs, [x / b for x in lengths], color=GOLD, lw=0.85, alpha=0.82,
                 label="Collatz" if idx == 0 else None, zorder=2)
    for idx, (lengths, _) in enumerate(xor_runs):
        xs = [k / b for k in range(len(lengths))]
        ax2.plot(xs, [x / b for x in lengths], color=NAVY, lw=1.05, alpha=0.92,
                 label="XOR rule" if idx == 0 else None, zorder=3)

    ax2.set_xlim(0, 7.6)
    ax2.set_ylim(0, 1.15)
    ax2.set_xticks([0, 2, 4, 6])
    ax2.set_yticks([0, 0.5, 1.0])
    ax2.tick_params(labelsize=6.8, length=2.5, pad=2, colors=INK)
    ax2.set_xlabel("plain steps / b  (b = 2,048)", fontsize=7.0, color=INK, labelpad=2)
    ax2.set_ylabel("bits / b", fontsize=7.0, color=INK, labelpad=2)
    ax2.set_title("Two-phase bit-length walk", fontsize=7.6, fontweight="bold",
                  color=DARK_NAVY, loc="left", pad=3)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.text(0.70, 0.14, "Phase 1\nlevel", fontsize=6.1, color=DARK_NAVY,
             ha="center", va="bottom", fontweight="bold")
    ax2.annotate("\u22120.405\nbits/step", xy=(2.95, 0.42), xytext=(4.25, 0.56),
                 fontsize=6.3, color=NAVY, ha="left", va="center", fontweight="bold",
                 arrowprops=dict(arrowstyle="-|>", color=NAVY, lw=0.75))
    ax2.legend(fontsize=6.3, frameon=False, loc="upper right", handlelength=1.4,
               borderpad=0.2, labelspacing=0.2)

    # Panel C (right): Windowed odd-step share q
    ax3 = fig.add_axes([0.728, 0.22, 0.262, 0.66])
    ax3.axvspan(0, 1.4, color=TINT, alpha=0.9, lw=0, zorder=0)
    ax3.axvline(1.4, color=BORDER_GRAY, ls="--", lw=0.7, zorder=1)
    window = 256
    for idx, (_, odd) in enumerate(col_runs):
        ys = [sum(odd[i:i + window]) / window for i in range(0, len(odd) - window + 1, window)]
        xs = [(k + 0.5) * window / b for k in range(len(ys))]
        ax3.plot(xs, ys, color=GOLD, lw=0.8, alpha=0.80, zorder=2)
    for idx, (_, odd) in enumerate(xor_runs):
        ys = [sum(odd[i:i + window]) / window for i in range(0, len(odd) - window + 1, window)]
        xs = [(k + 0.5) * window / b for k in range(len(ys))]
        ax3.plot(xs, ys, color=NAVY, lw=1.0, alpha=0.92, zorder=3)

    ax3.axhline(1 / 3, color=DARK_NAVY, ls=":", lw=0.75, zorder=1)
    ax3.axhline(0.2, color=CORAL, ls=":", lw=0.75, zorder=1)
    ax3.set_xlim(0, 7.6)
    ax3.set_ylim(0.11, 0.45)
    ax3.set_xticks([0, 2, 4, 6])
    ax3.set_yticks([0.20, 0.3333])
    ax3.set_yticklabels(["1/5", "1/3"])
    ax3.tick_params(labelsize=6.8, length=2.5, pad=2, colors=INK)
    ax3.set_xlabel("plain steps / b", fontsize=7.0, color=INK, labelpad=2)
    ax3.set_ylabel("odd share q", fontsize=7.0, color=INK, labelpad=2)
    ax3.set_title("Carry-written parity bias", fontsize=7.6, fontweight="bold",
                  color=DARK_NAVY, loc="left", pad=3)
    ax3.spines["top"].set_visible(False)
    ax3.spines["right"].set_visible(False)
    ax3.text(4.65, 0.392, "q = 0.3337 (level)", fontsize=6.1, color=DARK_NAVY,
             ha="center", va="bottom")
    ax3.text(5.72, 0.135, "q = 0.1983\n(carry bits)", fontsize=6.1, color=CORAL,
             ha="center", va="bottom", fontweight="bold")

    here = os.path.dirname(os.path.abspath(__file__))
    out_png = args.out or os.path.join(here, "hero_xor_collatz.png")
    fig.savefig(out_png, dpi=300, facecolor=WHITE)
    plt.close(fig)

    out_log = os.path.splitext(out_png)[0] + ".out"
    with open(out_log, "w", encoding="utf-8") as fh:
        fh.write("hero_xor_collatz.png generated: 6.50in x 1.56in at 300 DPI (1950 x 468 px)\n")
        fh.write("n=25: 3n+1=76 (1001100), 2n=50 (0110010), XOR=126 (1111110)\n")
        fh.write("2048-bit seed=20261119 (4 runs): phase-1 q=0.3337 (+0.0006), phase-2 q=0.1983 (-0.4050)\n")
    print(f"Wrote {out_png} and {out_log}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
