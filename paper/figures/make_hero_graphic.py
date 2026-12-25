#!/usr/bin/env python3
"""Generate Page-1 wide-banner hero graphic (1:1 print scale, 6.30in x 1.52in, 300 DPI).

Shows the three mathematical stages of the Toeplitz involution count:
(a) Toeplitz diagonal pairing (n = 4) and the rank-1 minor criterion;
(b) The pencil of q + 1 commutative polynomial algebras meeting in scalars;
(c) The exact count phi(n, q) in odd and even characteristic.
"""

from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyBboxPatch, Rectangle

HERE = Path(__file__).resolve().parent

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#D49B1A"
AMBER_INK = "#8A5A00"
AMBER_BG = "#FDF6E7"
GREEN = "#1E6B45"
GREEN_BG = "#EAF5EF"
TINT = "#EDF3F7"
PANEL = "#F2F4F6"
RULE = "#A6BCCB"
MUTED = "#4A5568"
INK = "#1A1A1A"

DIAG_COLORS = ["#9EC5E8", "#F4B183", "#8FD3B6"]
WRAP_COLORS = ["#DCEBF8", "#FCE3D2", "#D9F2E7"]

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "mathtext.fontset": "dejavusans",
    "text.color": INK,
})


def rounded_box(ax, x, y, w, h, edge, fill, lw=0.9, r=0.045):
    ax.add_patch(
        FancyBboxPatch(
            (x, y),
            w,
            h,
            boxstyle=f"round,pad=0.01,rounding_size={r}",
            linewidth=lw,
            edgecolor=edge,
            facecolor=fill,
            zorder=2,
        )
    )


def main():
    # Exact 1:1 print scale: 6.30in x 1.52in (aspect ratio 4.14:1)
    fig = plt.figure(figsize=(6.30, 1.52), dpi=300)
    ax = fig.add_axes([0.0, 0.0, 1.0, 1.0])
    ax.set_xlim(0.0, 6.30)
    ax.set_ylim(0.0, 1.52)
    ax.axis("off")

    # Subtle panel separators
    ax.plot([2.06, 2.06], [0.05, 1.46], color=RULE, lw=0.6, zorder=1)
    ax.plot([4.16, 4.16], [0.05, 1.46], color=RULE, lw=0.6, zorder=1)

    # ---------------- Panel (a): Diagonal pairing (n = 4) ----------------
    ax.text(0.07, 1.41, "(a) Diagonal pairing (n = 4)", fontsize=8.2,
            weight="bold", color=NAVY, va="center")
    n = 4
    x0, y0, cell = 0.07, 0.28, 0.248
    for i in range(n):
        for j in range(n):
            d = i - j
            if d == 0:
                face, lab = "#E2E8F0", r"$c_0$"
            elif d > 0:
                face, lab = DIAG_COLORS[d - 1], rf"$u_{d}$"
            else:
                k = d + n
                face, lab = WRAP_COLORS[k - 1], rf"$v_{k}$"
            ax.add_patch(
                Rectangle(
                    (x0 + j * cell, y0 + (n - 1 - i) * cell),
                    cell,
                    cell,
                    facecolor=face,
                    edgecolor="white",
                    lw=0.85,
                    zorder=2,
                )
            )
            ax.text(
                x0 + (j + 0.5) * cell,
                y0 + (n - 0.5 - i) * cell,
                lab,
                ha="center",
                va="center",
                fontsize=8.0,
                zorder=3,
            )

    tx = 1.13
    ax.text(tx, 1.18, r"$u_i = c_i$", fontsize=8.0, va="center")
    ax.text(tx, 0.97, r"$v_i = c_{i-n}$", fontsize=8.0, va="center")
    ax.text(tx, 0.72, r"$T^2$ Toeplitz:", fontsize=8.0, weight="bold",
            color=DARK_NAVY, va="center")
    ax.text(tx, 0.51, r"$u_i v_k = v_i u_k$", fontsize=8.0, va="center")
    ax.text(tx, 0.30, r"$u = 0$ or $v = \theta u$", fontsize=8.0,
            color=NAVY, va="center")
    ax.text(0.07, 0.11, "Same hue = paired diagonals", fontsize=8.0,
            color=MUTED, va="center")

    # ---------------- Panel (b): q + 1 polynomial algebras ----------------
    ax.text(2.14, 1.41, "(b) Pencil of q + 1 algebras", fontsize=8.2,
            weight="bold", color=NAVY, va="center")
    cx, cy = 3.10, 0.70
    boxes = [
        (2.15, 0.95, 0.82, 0.32, r"$\mathcal{U}\cong R_0$", TINT, NAVY),
        (2.15, 0.12, 0.82, 0.32, r"$\mathcal{L}\cong R_0$", TINT, NAVY),
        (3.23, 0.95, 0.85, 0.32, r"$\mathcal{C}_\theta\cong R_\theta$", AMBER_BG, GOLD),
        (3.23, 0.12, 0.85, 0.32, r"$\mathcal{C}_{\theta'}\cong R_{\theta'}$", AMBER_BG, GOLD),
    ]
    for bx, by, bw, bh, lab, fill, edge in boxes:
        ex = bx + bw * 0.5
        ey = by if by > cy else by + bh
        ax.plot([cx, ex], [cy, ey], color=edge, lw=1.15, zorder=1)
        rounded_box(ax, bx, by, bw, bh, edge, fill, lw=0.85, r=0.04)
        ax.text(bx + bw * 0.5, by + bh * 0.5, lab, ha="center", va="center",
                fontsize=8.0, zorder=3)

    ax.add_patch(
        Circle((cx, cy), 0.245, facecolor=PANEL, edgecolor=DARK_NAVY, lw=1.0, zorder=3)
    )
    ax.text(cx, cy, r"$\mathbb{F}_q I_n$", ha="center", va="center",
            fontsize=8.1, weight="bold", color=DARK_NAVY, zorder=4)
    ax.text(3.67, 0.70, r"$\theta \neq 0$", ha="center", va="center",
            fontsize=8.0, color=MUTED)
    ax.text(2.43, 0.70, r"size $q^n$", ha="center", va="center",
            fontsize=8.0, color=MUTED)

    # ---------------- Panel (c): Exact counts phi(n, q) ----------------
    ax.text(4.24, 1.41, r"(c) Exact count $\phi(n, q)$", fontsize=8.2,
            weight="bold", color=NAVY, va="center")

    rounded_box(ax, 4.24, 0.75, 1.99, 0.55, GREEN, GREEN_BG, lw=0.9, r=0.045)
    ax.text(5.235, 1.18, "Odd q  (CRT primary factors)",
            ha="center", va="center", fontsize=8.0, weight="bold", color=GREEN, zorder=3)
    ax.text(5.235, 0.91, r"$2 + \sum_{\theta\neq 0}(2^{r_n(\theta)} - 2)$",
            ha="center", va="center", fontsize=8.2, zorder=3)

    rounded_box(ax, 4.24, 0.07, 1.99, 0.61, GOLD, AMBER_BG, lw=0.9, r=0.045)
    ax.text(5.235, 0.57, r"Even q  ($h^2 = 0$ pairing)",
            ha="center", va="center", fontsize=8.0, weight="bold", color=AMBER_INK, zorder=3)
    ax.text(5.235, 0.37, r"$(q+1)q^{n/2}-q$  (even $n$)",
            ha="center", va="center", fontsize=8.0, zorder=3)
    ax.text(5.235, 0.17, r"$2q^{(n-1)/2}-1$  (odd $n$)",
            ha="center", va="center", fontsize=8.0, zorder=3)

    out_png = HERE / "hero_graphic.png"
    fig.savefig(out_png, dpi=300, facecolor="white")
    plt.close(fig)

    out_log = HERE / "hero_graphic.out"
    out_log.write_text(
        "hero_graphic.png: 6.30in x 1.52in at 300 DPI (1890 x 456 px, AR=4.14:1)\n",
        encoding="utf-8",
    )
    print(f"Wrote {out_png} and {out_log}")


if __name__ == "__main__":
    main()
