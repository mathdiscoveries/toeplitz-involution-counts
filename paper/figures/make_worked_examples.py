#!/usr/bin/env python3
"""Generate worked-examples matrix figure (7.14in x 2.26in, 300 DPI).

Displays every involutory Toeplitz matrix for two concrete instances:
  - F_3, n = 2: phi(2, 3) = 4 (2 scalars + 2 in C_1);
  - F_2, n = 4: phi(4, 2) = 10 (1 scalar + 3 in U + 3 in L + 3 in C_1).
"""

from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import compute  # noqa: E402

NAVY = "#1B4F72"
ORANGE = "#D96B27"
GREEN = "#1E6B45"
SCALAR = "#94A3B8"
INK = "#1A1A1A"
MUTED = "#4A5568"
RULE = "#CBD5E1"

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "mathtext.fontset": "dejavusans",
    "text.color": INK,
})


def tint(hex_color, amount):
    rgb = [int(hex_color[i:i + 2], 16) for i in (1, 3, 5)]
    mixed = [round(255 - (255 - c) * amount) for c in rgb]
    return "#%02x%02x%02x" % tuple(mixed)


def family_of(F, n, c):
    if not any(c[d] for d in range(2 * n - 1) if d != n - 1):
        return "scalar"
    owners = compute.memberships(F, n, c)
    o = owners[0]
    return f"C{o[1]}" if isinstance(o, tuple) else o


def draw_matrix(ax, x, y, rows, color, cell, fsize):
    n = len(rows)
    for i in range(n):
        for j in range(n):
            v = rows[i][j]
            face = tint(color, 0.30) if v else "#F8FAFC"
            ax.add_patch(
                Rectangle(
                    (x + j * cell, y + (n - 1 - i) * cell),
                    cell,
                    cell,
                    facecolor=face,
                    edgecolor="white",
                    lw=0.9,
                    zorder=2,
                )
            )
            ax.text(
                x + (j + 0.5) * cell,
                y + (n - 0.5 - i) * cell,
                str(v),
                ha="center",
                va="center",
                fontsize=fsize,
                weight="bold" if v else "normal",
                color=INK if v else MUTED,
                zorder=3,
            )


def main():
    fig = plt.figure(figsize=(7.14, 2.26), dpi=300)
    ax = fig.add_axes([0.0, 0.0, 1.0, 1.0])
    ax.set_xlim(0.0, 7.14)
    ax.set_ylim(0.0, 2.26)
    ax.axis("off")

    colors = {"scalar": SCALAR, "U": NAVY, "L": GREEN, "C1": ORANGE}

    # ---------------- Top band: F_3, n = 2 ----------------
    F3 = compute.field(3)
    inv3 = compute.involution_coeffs(F3, 2)
    g3 = {}
    for c in inv3:
        g3.setdefault(family_of(F3, 2, c), []).append(c)

    ax.text(0.10, 2.13, r"(a) $\mathbb{F}_3$, $n = 2$:  $\phi(2, 3) = 4$",
            fontsize=8.6, weight="bold", color=NAVY, va="center")
    x = 0.10
    for fam, lab in [("scalar", r"Scalars $\pm I_2$ (2)"),
                     ("C1", r"$\mathcal{C}_1$: $x^2 - 1$ splits, $r = 2$ (2)")]:
        mats = g3.get(fam, [])
        ax.text(x, 1.92, lab, fontsize=7.8, weight="bold",
                color=INK if fam != "scalar" else MUTED, va="center")
        for k, c in enumerate(mats):
            draw_matrix(ax, x + k * 0.54, 1.40, compute.toeplitz_rows(2, c),
                        colors[fam], cell=0.21, fsize=7.8)
        x += max(len(mats), 1) * 0.54 + 0.42

    ax.text(3.38, 1.83, r"$\mathcal{C}_2$: $x^2 - 2$ is irreducible over $\mathbb{F}_3$ ($r = 1$), adding 0.",
            fontsize=7.8, color=MUTED, va="center")
    ax.text(3.38, 1.63, r"$\mathcal{U}, \mathcal{L}$: only scalars $\pm I_2$ ($N_0 = 2$ for odd $q$).",
            fontsize=7.8, color=MUTED, va="center")
    ax.text(3.38, 1.43, r"Exact sum: $2 + (2^2 - 2) + (2^1 - 2) = 4$.",
            fontsize=7.9, color=INK, va="center")

    ax.plot([0.10, 7.04], [1.29, 1.29], color=RULE, lw=0.8)

    # ---------------- Bottom band: F_2, n = 4 ----------------
    F2 = compute.field(2)
    inv2 = compute.involution_coeffs(F2, 4)
    g2 = {}
    for c in inv2:
        g2.setdefault(family_of(F2, 4, c), []).append(c)

    ax.text(0.10, 1.15,
            r"(b) $\mathbb{F}_2$, $n = 4$:  $\phi(4, 2) = 10 = 3 \cdot 2^2 - 2$  (Conjecture 3.2)",
            fontsize=8.6, weight="bold", color=NAVY, va="center")

    cell4 = 0.145
    step4 = 0.655
    x = 0.10
    specs = [
        ("scalar", r"$I_4$ (1)"),
        ("U", r"$\mathcal{U}$: $I_4 + h$, $h^2 = 0$ (3)"),
        ("L", r"$\mathcal{L}$: transposes (3)"),
        ("C1", r"$\mathcal{C}_1$: circulants (3)"),
    ]
    for fam, lab in specs:
        mats = g2.get(fam, [])
        ax.text(x, 0.94, lab, fontsize=7.8, weight="bold",
                color=colors[fam] if fam != "scalar" else MUTED, va="center")
        for k, c in enumerate(mats):
            draw_matrix(ax, x + k * step4, 0.28, compute.toeplitz_rows(4, c),
                        colors[fam], cell=cell4, fsize=7.3)
        x += len(mats) * step4 + 0.16

    ax.text(0.10, 0.11,
            r"In characteristic 2, each of $\mathcal{U}, \mathcal{L} \cong \mathbb{F}_2[x]/(x^4)$ and "
            r"$\mathcal{C}_1 \cong \mathbb{F}_2[x]/(x^4 - 1)$ holds $2^2 = 4$ involutions sharing $I_4$: "
            r"$1 + 3 + 3 + 3 = 10$.",
            fontsize=7.6, color=MUTED, va="center")

    out_png = HERE / "worked_examples.png"
    fig.savefig(out_png, dpi=300, facecolor="white")
    plt.close(fig)

    out_log = HERE / "worked_examples.out"
    out_log.write_text(
        f"worked_examples.png: 7.14in x 2.26in at 300 DPI\n"
        f"F_3 n=2: total={len(inv3)}, groups={ {k: len(v) for k, v in g3.items()} }\n"
        f"F_2 n=4: total={len(inv2)}, groups={ {k: len(v) for k, v in g2.items()} }\n",
        encoding="utf-8",
    )
    print(f"Wrote {out_png} and {out_log}")


if __name__ == "__main__":
    main()
