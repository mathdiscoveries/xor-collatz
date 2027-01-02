#!/usr/bin/env python3
"""Generate Figure 1 showing the carry and XOR steps at 3, 5 and 25 and the alternating climb.

Two panels on a 7.40 in × 3.30 in canvas at 300 DPI.
  Panel A: Carry addition 2n + (n + 1) = 3n + 1 and XOR back-off for n = 3, 5, 25.
  Panel B: Right-aligned binary bit grid of A_16 = (4^16 - 1)/3 = 1010...101_2 (31 bits,
           125 steps to 3, peak 3*2^62 at step 63), exhibiting the F_2[x] Sierpinski pattern
           and locked-in 11-regime leading edge.
"""

import argparse
import os

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap
from matplotlib.patches import Rectangle
import numpy as np

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#D49B1A"
TINT = "#DCEAF4"
PANEL = "#F2F4F6"
MUTED = "#4A5568"
RULE = "#A6BCCB"
INK = "#1A1A1A"
WHITE = "#FFFFFF"


def h(n: int) -> int:
    return (3 * n + 1) ^ (2 * n)


def step(n: int) -> int:
    return (n >> 1) if (n & 1) == 0 else h(n)


def carries(a: int, b: int, width: int):
    out = []
    c = 0
    for k in range(width):
        out.append(c)
        s = ((a >> k) & 1) + ((b >> k) & 1) + c
        c = s >> 1
    return out


def draw_carry_panel(ax):
    ax.set_xlim(0, 12.2)
    ax.set_ylim(0, 16.5)
    ax.axis("off")

    ax.text(0.0, 16.25, "A. Carry-driven odd step: 3n+1 = 2n + (n+1), then XOR 2n",
            fontsize=8.0, fontweight="bold", color=DARK_NAVY, va="top", ha="left")

    cases = [
        (3, 15.10),
        (5, 9.95),
        (25, 4.80),
    ]
    x_lbl = 0.05
    x_right = 11.45
    dx = 0.68

    for n, y_top in cases:
        a = 2 * n
        b = n + 1
        tot = a + b
        res = h(n)
        w = max(tot.bit_length(), res.bit_length())
        cvec = carries(a, b, w)
        x0 = x_right - (w - 1) * dx

        ax.text(x_lbl, y_top, f"n = {n} ({n:b}\u2082)  \u2192  h({n}) = {res}   [no carries \u2192 n+1 = {b}]",
                fontsize=6.9, fontweight="bold", color=NAVY, va="top", ha="left")

        # Carry row
        y_c = y_top - 0.85
        ax.text(x_lbl + 0.15, y_c, "carries", fontsize=6.3, color=GOLD,
                fontweight="bold", va="center", ha="left")
        for idx in range(w):
            place = w - 1 - idx
            if cvec[place]:
                ax.text(x0 + idx * dx, y_c, "c", fontsize=6.6, color=GOLD,
                        fontweight="bold", ha="center", va="center", family="DejaVu Sans Mono")

        row_specs = [
            (f"2n    = {a:3d}", format(a, f"0{w}b"), MUTED, False, False),
            (f"+ n+1 = {b:3d}", format(b, f"0{w}b"), MUTED, False, False),
            (f"=3n+1 = {tot:3d}", format(tot, f"0{w}b"), DARK_NAVY, True, False),
            (f"XOR2n = {a:3d}", format(a, f"0{w}b"), MUTED, True, False),
            (f"= res = {res:3d}", format(res, f"0{w}b"), NAVY, True, True),
        ]
        dy = 0.72
        for r_i, (lbl, bstr, col, shade_diff, bold_res) in enumerate(row_specs):
            y = y_c - (r_i + 1) * dy
            ax.text(x_lbl + 0.15, y, lbl, fontsize=6.3, color=col,
                    fontweight="bold" if bold_res else "normal",
                    va="center", ha="left", family="DejaVu Sans Mono")
            for idx, ch in enumerate(bstr):
                place = w - 1 - idx
                differs = bool((res >> place) & 1)
                cx = x0 + idx * dx
                if shade_diff and differs:
                    ax.add_patch(Rectangle((cx - 0.28, y - 0.30), 0.56, 0.60,
                                           facecolor=TINT, edgecolor="none", zorder=1))
                ax.text(cx, y, ch, fontsize=6.8,
                        color=NAVY if (bold_res and differs) else col,
                        fontweight="bold" if (bold_res and differs) else "normal",
                        ha="center", va="center", family="DejaVu Sans Mono", zorder=2)
            if r_i in (1, 3):
                ax.plot([x0 - 0.34, x_right + 0.34], [y - 0.36, y - 0.36],
                        color=DARK_NAVY, lw=0.6)


def draw_alternating_grid(ax):
    k = 16
    start = ((1 << (2 * k)) - 1) // 3
    rows = [start]
    while rows[-1] != 3:
        rows.append(step(rows[-1]))
    width = max(r.bit_length() for r in rows)
    n_rows = len(rows)
    grid = np.full((n_rows, width), np.nan)
    for i, r in enumerate(rows):
        bstr = format(r, "b")
        grid[i, width - len(bstr):] = [int(ch) for ch in bstr]

    cmap = ListedColormap(["#DCEAF4", NAVY])
    cmap.set_bad(PANEL)

    ax.imshow(np.ma.masked_invalid(grid), cmap=cmap, vmin=0, vmax=1,
              aspect="auto", interpolation="nearest")

    # Right strip marking odd steps
    odd_col = np.array([[r & 1] for r in rows], dtype=float)
    ax.imshow(odd_col, cmap=ListedColormap([WHITE, GOLD]), vmin=0, vmax=1,
              aspect="auto", interpolation="nearest",
              extent=(width + 1.0, width + 3.5, n_rows - 0.5, -0.5))

    ax.set_xlim(-0.5, width + 3.8)
    ax.set_ylim(n_rows - 0.5, -0.5)
    ax.set_yticks([0, 32, 63, 94, 125])
    ax.set_yticklabels(["0", "32", "63 (peak)", "94", "125 (3)"], fontsize=6.8, color=INK)
    ax.set_xticks([])
    ax.set_ylabel("plain step t", fontsize=7.2, color=INK, labelpad=2)
    ax.set_xlabel("binary bits right-aligned (navy=1, light=0)  |  gold bar = odd step",
                  fontsize=6.6, color=INK, labelpad=3)
    ax.set_title("B. Orbit of A\u2081\u2086 = (4\u00b9\u2076\u22121)/3: F\u2082[x] triangle & 11-regime",
                 fontsize=8.0, fontweight="bold", color=DARK_NAVY, loc="left", pad=5)

    # Annotate peak row 63 (3 * 2^62 = 64 bits) and locked-in 11 edge
    ax.annotate("locked 11\nleading edge", xy=(17, 29), xytext=(1.5, 16),
                fontsize=6.6, fontweight="bold", color=DARK_NAVY,
                arrowprops=dict(arrowstyle="-|>", color=DARK_NAVY, lw=0.85),
                ha="left", va="center")
    ax.annotate("62 halvings\n3\u00b72\u2076\u00b2 \u2192 3", xy=(35, 96), xytext=(6, 108),
                fontsize=6.6, color=NAVY, fontweight="bold",
                arrowprops=dict(arrowstyle="-|>", color=NAVY, lw=0.85),
                ha="left", va="center")

    for side in ax.spines.values():
        side.set_visible(False)

    return start, n_rows - 1, max(rows), width


def main(argv=None):
    parser = argparse.ArgumentParser(description="Generate Figure 2 (carry anatomy and alternating grid).")
    parser.add_argument("-o", "--out", default=None, help="Output PNG path.")
    args = parser.parse_args(argv)

    plt.rcParams.update({"font.family": "DejaVu Sans"})
    fig = plt.figure(figsize=(7.40, 3.30), dpi=300, facecolor=WHITE)

    ax_a = fig.add_axes([0.015, 0.02, 0.455, 0.94])
    ax_b = fig.add_axes([0.555, 0.11, 0.430, 0.80])

    draw_carry_panel(ax_a)
    start, steps_to_3, peak, max_bits = draw_alternating_grid(ax_b)

    here = os.path.dirname(os.path.abspath(__file__))
    out_png = args.out or os.path.join(here, "step_anatomy.png")
    fig.savefig(out_png, dpi=300, facecolor=WHITE)
    plt.close(fig)

    out_log = os.path.splitext(out_png)[0] + ".out"
    with open(out_log, "w", encoding="utf-8") as fh:
        fh.write("step_anatomy.png generated: 7.40in x 3.30in at 300 DPI\n")
        fh.write(f"Panel A: n=3 -> {h(3)}, n=5 -> {h(5)}, n=25 -> {h(25)}\n")
        fh.write(f"Panel B: A_16 = {start} ({start.bit_length()} bits), {steps_to_3} steps to 3, peak {peak} ({max_bits} bits)\n")
    print(f"Wrote {out_png} and {out_log}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
