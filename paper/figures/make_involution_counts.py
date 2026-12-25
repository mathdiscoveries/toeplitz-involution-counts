#!/usr/bin/env python3
"""Generate Section 6.1 empirical count plot (7.14in x 2.35in, 300 DPI).

Plots exact phi(n, q) for 1 <= n <= plot_n_max across even q in {2, 4, 8}
and odd q in {3, 5, 7, 9} on a base-2 log scale. Every plotted value and the
cutoff plot_n_max are read from numbers.json, written by the hermetic
compute.py replay (keys plot_phi_<q>_<n>); this script computes no values.
Filled markers mark cases also checked by exhaustive matrix enumeration in
compute.py (imported directly from compute.brute_cases); open markers mark
exact theorem values.

Coincident values at n = 1 are rendered once as a single shared marker with a
callout; coincident pairs at n >= 2 are offset horizontally so no two markers
overlap, verified in display-point coordinates before saving.
"""

from collections import defaultdict
import json
import math
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent
PAPER_DIR = HERE.parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(PAPER_DIR))
from compute import brute_cases  # noqa: E402

NUMBERS = PAPER_DIR / "numbers.json"

NAVY = "#1B4F72"
ORANGE = "#D96B27"
GREEN = "#1E6B45"
GOLD = "#C88A04"
INK = "#1A1A1A"
MUTED = "#4A5568"
GRID = "#E2E8F0"

SLOTS = [NAVY, ORANGE, GREEN, GOLD]

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "mathtext.fontset": "dejavusans",
    "font.size": 8.2,
    "axes.edgecolor": MUTED,
    "axes.labelcolor": INK,
    "xtick.color": MUTED,
    "ytick.color": MUTED,
    "text.color": INK,
})


def compute_x_positions(ns, qs, vals_by_q, tie_half=0.27, near_half=0.19, tight_log2=0.65):
    """Compute per-(q, n) x coordinates so coincident and close points separate cleanly."""
    xs_by_q = {q: [] for q in qs}
    for idx, n in enumerate(ns):
        if n == 1:
            for q in qs:
                xs_by_q[q].append(float(n))
            continue

        # Group series by exact value at this n.
        by_val = defaultdict(list)
        for slot, q in enumerate(qs):
            by_val[vals_by_q[q][idx]].append((slot, q))

        # Check if distinct values are tightly spaced vertically.
        sorted_vals = sorted(by_val.keys())
        tight_vals = set()
        for a, b in zip(sorted_vals, sorted_vals[1:]):
            if math.log2(b) - math.log2(a) < tight_log2:
                tight_vals.add(a)
                tight_vals.add(b)

        # Assign horizontal offsets.
        offset_for_q = {}
        tight_rank = 0
        for v in sorted_vals:
            group = by_val[v]
            if len(group) >= 2:
                m = len(group)
                for k, (_, q) in enumerate(group):
                    offset_for_q[q] = (k - 0.5 * (m - 1)) * (2.0 * tie_half)
            else:
                q = group[0][1]
                if v in tight_vals:
                    offset_for_q[q] = -near_half if (tight_rank % 2 == 0) else near_half
                    tight_rank += 1
                else:
                    offset_for_q[q] = 0.0

        for q in qs:
            xs_by_q[q].append(n + offset_for_q[q])
    return xs_by_q


def load_series(values, qs, ns):
    """Plotted phi(n, q) values from numbers.json, keyed plot_phi_<q>_<n>."""
    return {q: [int(values[f"plot_phi_{q}_{n}"]["raw"]) for n in ns] for q in qs}


def main():
    values = json.loads(NUMBERS.read_text(encoding="utf-8"))["values"]
    ns = list(range(1, int(values["plot_n_max"]["raw"]) + 1))
    brute_pairs = {(q, n) for q, n, _ in brute_cases()}

    fig, axes = plt.subplots(1, 2, figsize=(7.14, 2.35), dpi=300)
    panels = [
        (axes[0], [2, 4, 8], "Even q: parity sawtooth (Theorems 3-4)"),
        (axes[1], [3, 5, 7, 9], r"Odd q: factor counts $r_n(\theta)$ (Theorem 1)"),
    ]
    markers = ["o", "s", "D", "^"]
    marker_size = 3.8
    marker_edge = 0.95
    outer_diam_pt = marker_size + marker_edge

    log_lines = [
        f"involution_counts.png: exact phi(n, q) for n = 1..{ns[-1]}, read from numbers.json",
        f"brute_pairs derived from compute.brute_cases(): {len(brute_pairs)} pairs",
    ]
    drawn_markers = []

    for p_idx, (ax, qs, title) in enumerate(panels):
        vals_by_q = load_series(values, qs, ns)
        for q in qs:
            filled_ns = [n for n in ns if (q, n) in brute_pairs]
            log_lines.append(
                f"q={q} (filled n={filled_ns}): "
                + ", ".join(f"{n}:{v}" for n, v in zip(ns, vals_by_q[q]))
            )

        # Verify all series coincide and are brute-checked at n = 1.
        v1_set = {vals_by_q[q][0] for q in qs}
        assert len(v1_set) == 1, f"Expected coincidence at n=1, got {v1_set}"
        assert all((q, 1) in brute_pairs for q in qs), "Expected all n=1 cases brute-checked"
        v1 = next(iter(v1_set))

        xs_by_q = compute_x_positions(ns, qs, vals_by_q, tight_log2=1.25 if p_idx == 0 else 0.70)
        panel_pts = []

        # Draw connecting lines first.
        for slot, q in enumerate(qs):
            color = SLOTS[slot]
            ax.plot(xs_by_q[q], vals_by_q[q], color=color, lw=1.35, zorder=2)

        # Draw single shared marker at n = 1 (all q coincide and are brute-checked).
        ax.plot(
            [1.0],
            [v1],
            marker="o",
            markersize=4.8,
            markeredgewidth=0.95,
            color=MUTED,
            markerfacecolor=MUTED,
            markeredgecolor=INK,
            zorder=4,
        )
        panel_pts.append((1.0, v1, f"n=1 all q={qs}"))

        # Draw individual markers for n >= 2.
        for slot, q in enumerate(qs):
            color = SLOTS[slot]
            for x, n, v in zip(xs_by_q[q][1:], ns[1:], vals_by_q[q][1:]):
                filled = (q, n) in brute_pairs
                ax.plot(
                    [x],
                    [v],
                    marker=markers[slot],
                    markersize=marker_size,
                    markeredgewidth=marker_edge,
                    color=color,
                    markerfacecolor=color if filled else "white",
                    markeredgecolor=color,
                    zorder=3,
                )
                panel_pts.append((x, v, f"q={q},n={n}"))

            y_off = 0
            if q == 5:
                y_off = -1.5
            elif q == 7:
                y_off = 1.5
            ax.annotate(
                f"q = {q}",
                xy=(xs_by_q[q][-1], vals_by_q[q][-1]),
                xytext=(5, y_off),
                textcoords="offset points",
                va="center",
                fontsize=8.0,
                weight="bold",
                color=color,
            )

        ax.set_yscale("log", base=2)
        ax.set_xticks(ns)
        ax.set_xlim(0.45, 13.75)
        ax.set_xlabel("Matrix size n", fontsize=8.3)
        ax.set_title(title, fontsize=8.6, weight="bold", color=NAVY, loc="left", pad=6)
        ax.grid(True, color=GRID, lw=0.6, zorder=0)
        ax.spines["top"].set_visible(False)
        ax.spines["right"].set_visible(False)
        ax.tick_params(labelsize=7.8)
        drawn_markers.append((ax, title, panel_pts))

    # Clean callouts for the shared n = 1 coincident point in each panel.
    axes[0].set_ylabel(r"$\phi(n, q)$  (base-2 log scale)", fontsize=8.3)
    axes[0].set_ylim(2**-1.2, 2**22.5)
    axes[0].annotate(
        "q = 2, 4, 8 coincide",
        xy=(1.0, 1.0),
        xytext=(12, -2),
        textcoords="offset points",
        va="center",
        ha="left",
        fontsize=7.3,
        color=MUTED,
        arrowprops=dict(arrowstyle="-", color=MUTED, lw=0.7, shrinkA=1, shrinkB=4),
        zorder=5,
    )

    axes[1].set_ylim(2**0.35, 2**11.35)
    axes[1].annotate(
        "q = 3, 5, 7, 9\ncoincide",
        xy=(1.0, 2.0),
        xytext=(0.72, 2**6.2),
        va="center",
        ha="left",
        fontsize=7.3,
        color=MUTED,
        arrowprops=dict(arrowstyle="->", mutation_scale=8,
                        color=MUTED, lw=0.75, shrinkA=2, shrinkB=5),
        zorder=5,
    )
    axes[1].plot([], [], marker="o", markersize=4.6, color=MUTED,
                 markerfacecolor=MUTED, ls="none", label="Exhaustive enumeration + formula")
    axes[1].plot([], [], marker="o", markersize=4.6, color=MUTED,
                 markerfacecolor="white", ls="none", label="Exact formula only")
    axes[1].legend(loc="upper left", frameon=True, facecolor="white",
                   edgecolor=GRID, fontsize=7.5, borderpad=0.32, handletextpad=0.4)

    fig.tight_layout(pad=0.55, w_pad=0.95)
    fig.canvas.draw()

    # Exact display-point collision check across every pair of drawn markers.
    pt_per_px = 72.0 / fig.dpi
    for ax, title, pts in drawn_markers:
        coords_pt = [
            (ax.transData.transform((x, y)) * pt_per_px, label)
            for x, y, label in pts
        ]
        min_d = float("inf")
        closest = None
        for i in range(len(coords_pt)):
            (x1, y1), l1 = coords_pt[i]
            for j in range(i + 1, len(coords_pt)):
                (x2, y2), l2 = coords_pt[j]
                d = math.hypot(x1 - x2, y1 - y2)
                if d < min_d:
                    min_d = d
                    closest = (l1, l2)
        log_lines.append(
            f"min_marker_center_dist ({title[:6]}): {min_d:.2f} pt "
            f"(outer_diam={outer_diam_pt:.2f} pt, closest={closest})"
        )
        assert min_d >= outer_diam_pt * 1.45, (
            f"Marker overlap in {title}: min_d={min_d:.2f} pt < {outer_diam_pt * 1.45:.2f} pt "
            f"for {closest}"
        )

    out_png = HERE / "involution_counts.png"
    fig.savefig(out_png, dpi=300, facecolor="white")
    plt.close(fig)

    out_log = HERE / "involution_counts.out"
    out_log.write_text("\n".join(log_lines) + "\n", encoding="utf-8")
    print(f"Wrote {out_png} and {out_log}")
    for line in log_lines[-2:]:
        print(" ", line)


if __name__ == "__main__":
    main()
