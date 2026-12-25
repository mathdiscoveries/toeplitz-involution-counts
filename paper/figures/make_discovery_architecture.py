#!/usr/bin/env python3
"""Generate Section 1 Discovery & Proof Architecture schematic (7.14in x 2.60in, 300 DPI).

Shows:
  (i) What was found (exact counts for all prime powers q and sizes n >= 1);
  (ii) How it was found (four-step algebraic reduction);
  (iii) How each part was proved (Lean 4 pure kernel, exact replay, unsettled).

The Lean counts are read from the paper's `trust-boundary.json` (claims) and
from the committed `axioms.out` of the Lean library (theorems of the imported library modules),
so the schematic cannot drift from the trust boundary it summarizes.
"""

import json
from pathlib import Path
import re
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch

HERE = Path(__file__).resolve().parent
PAPER_DIR = HERE.parent
sys.path.insert(0, str(PAPER_DIR))
from compute import brute_cases  # noqa: E402

TRUST_JSON = PAPER_DIR / "trust-boundary.json"
LEAN_DIR = PAPER_DIR / ".." / ".." / ".." / "findings" / "toeplitz-involution-counts" / "lean"
if not LEAN_DIR.is_dir():
    # In the public repository this folder is paper/figures and the Lean package is the top level.
    LEAN_DIR = PAPER_DIR.parent
AXIOMS_OUT = LEAN_DIR / "ToeplitzInvolutionCounts" / "axioms.out"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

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

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "mathtext.fontset": "dejavusans",
    "text.color": INK,
})


def card(ax, x, y, w, h, edge, fill, lw=0.85, r=0.045):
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


def header_bar(ax, x, y, w, h, title, fill=NAVY):
    ax.add_patch(
        FancyBboxPatch(
            (x, y),
            w,
            h,
            boxstyle="round,pad=0.01,rounding_size=0.04",
            linewidth=0.0,
            facecolor=fill,
            zorder=3,
        )
    )
    ax.text(x + w * 0.5, y + h * 0.5, title, ha="center", va="center",
            fontsize=8.2, weight="bold", color="white", zorder=4)


def arrow(ax, x1, y1, x2, y2, color=NAVY):
    ax.add_patch(
        FancyArrowPatch(
            (x1, y1),
            (x2, y2),
            arrowstyle="-|>,head_length=4.2,head_width=2.6",
            linewidth=0.95,
            color=color,
            zorder=4,
        )
    )


def lean_counts():
    """Main/total Lean-kernel claims and verified library theorems, from the ledgers."""
    claims = json.loads(TRUST_JSON.read_text(encoding="utf-8"))["claims"]
    main_claims = [c for c in claims if c.get("in_main")]
    main_lean = sum(c.get("tier") == "lean_kernel" for c in main_claims)
    all_lean = sum(c.get("tier") == "lean_kernel" for c in claims)
    lines = [ln for ln in AXIOMS_OUT.read_text(encoding="utf-8").splitlines()
             if "depends on axioms" in ln or "does not depend on any axioms" in ln]
    used = set()
    for ln in lines:
        m = re.search(r"\[([^\]]*)\]", ln)
        if m:
            used.update(t.strip() for t in m.group(1).split(",") if t.strip())
    assert used <= STANDARD_AXIOMS, f"non-standard axioms in axioms.out: {used - STANDARD_AXIOMS}"
    return {
        "main_lean": main_lean,
        "main_total": len(main_claims),
        "all_lean": all_lean,
        "all_total": len(claims),
        "theorems": len(lines),
    }


def main():
    lc = lean_counts()
    fig = plt.figure(figsize=(7.14, 2.60), dpi=300)
    ax = fig.add_axes([0.0, 0.0, 1.0, 1.0])
    ax.set_xlim(0.0, 7.14)
    ax.set_ylim(0.0, 2.60)
    ax.axis("off")

    col_w = 2.25
    c1, c2, c3 = 0.06, 2.445, 4.83
    pad = 0.08

    # Column headers
    header_bar(ax, c1, 2.34, col_w, 0.22, "(i) What Was Found", NAVY)
    header_bar(ax, c2, 2.34, col_w, 0.22, "(ii) Algebraic Proof Pipeline", DARK_NAVY)
    header_bar(ax, c3, 2.34, col_w, 0.22, "(iii) How Each Part Was Proved", NAVY)

    # ---------------- Column (i): What Was Found ----------------
    card(ax, c1, 1.71, col_w, 0.56, NAVY, TINT)
    ax.text(c1 + pad, 2.18, r"Exact $\phi(n, q)$ for all $q = p^w, n \geq 1$",
            fontsize=7.5, weight="bold", color=NAVY, va="center", zorder=3)
    ax.text(c1 + pad, 1.99, r"Odd $q$: $2 + \sum_{\theta\neq 0}(2^{r_n(\theta)} - 2)$",
            fontsize=7.3, va="center", zorder=3)
    ax.text(c1 + pad, 1.78, r"Even $q$: $(q+1)q^{n/2}-q$ or $2q^{(n-1)/2}-1$",
            fontsize=7.1, va="center", zorder=3)

    card(ax, c1, 1.15, col_w, 0.49, GOLD, AMBER_BG)
    ax.text(c1 + pad, 1.54, "Conjecture 3.2 (KMS 2016) Settled",
            fontsize=7.5, weight="bold", color=AMBER_INK, va="center", zorder=3)
    ax.text(c1 + pad, 1.38, r"$\phi(2t, 2) = 3 \cdot 2^t - 2$ ($t \geq 1$)",
            fontsize=7.3, va="center", zorder=3)
    ax.text(c1 + pad, 1.23, r"Odd $n$: $\phi(2t+1, 2) = 2^{t+1} - 1$",
            fontsize=7.3, va="center", zorder=3)

    card(ax, c1, 0.60, col_w, 0.48, NAVY, TINT)
    ax.text(c1 + pad, 0.98, "Prime & Small-Size Results",
            fontsize=7.5, weight="bold", color=NAVY, va="center", zorder=3)
    ax.text(c1 + pad, 0.82, r"Explicit $\phi(\ell, q)$ via $\mathrm{ord}_\ell(q)$ (odd $q$, $\ell \ne p$)",
            fontsize=7.2, va="center", zorder=3)
    ax.text(c1 + pad, 0.68, r"Formula $2^{n-2}(q-1)+2$ fails at $n = 5$",
            fontsize=7.2, va="center", zorder=3)

    card(ax, c1, 0.05, col_w, 0.48, RULE, PANEL)
    ax.text(c1 + pad, 0.43, "Idempotents & KMS n = 3 Step",
            fontsize=7.5, weight="bold", color=DARK_NAVY, va="center", zorder=3)
    ax.text(c1 + pad, 0.27, r"$\iota(n, q)$ obeys odd-$q$ sum for all $q$",
            fontsize=7.2, va="center", zorder=3)
    ax.text(c1 + pad, 0.13, r"KMS p. 5 step fails ($p \geq 7$); $2p$ holds",
            fontsize=7.1, va="center", zorder=3)

    # ---------------- Column (ii): Proof Pipeline ----------------
    steps = [
        (1.91, 0.36, "1. Product Criterion (Lemma 19)",
         r"$AB$ Toeplitz $\Leftrightarrow \alpha_i \beta_{-j} = \alpha_{i-n}\beta_{n-j}$"),
        (1.43, 0.36, "2. Line Classification (Lemma 20)",
         r"$T^2$ Toeplitz $\Leftrightarrow T \in \mathcal{U} \cup \mathcal{L} \cup \bigcup \mathcal{C}_\theta$"),
        (0.95, 0.36, "3. Shift Algebras (Lemmas 22-23)",
         r"$\mathcal{C}_\theta \cong \mathbb{F}_q[x]/(x^n-\theta)$; $\mathcal{L} \cong \mathcal{U} \cong R_0$"),
        (0.05, 0.78, "4. Master Count & Local Solutions",
         r"Odd $q$: CRT ($N_\theta = 2^{r_n(\theta)}$, $N_0 = 2$)" + "\n"
         + r"Even $q$, $\theta \neq 0$: $h^2 = 0$ ($N_\theta = q^{n/2}$ or $1$)" + "\n"
         + r"Even $q$, triangular: $N_0 = q^{\lfloor n/2 \rfloor}$" + "\n"
         + r"Prime $\ell$: Frobenius orbits on $\ell$-th roots"),
    ]
    for sy, sh, stitle, sbody in steps:
        card(ax, c2, sy, col_w, sh, NAVY, "white", lw=0.85)
        ax.text(c2 + pad, sy + sh - 0.10, stitle, fontsize=7.4,
                weight="bold", color=NAVY, va="center", zorder=3)
        body_y = sy + (sh - 0.17) * 0.5 + 0.01 if sh > 0.5 else sy + 0.10
        ax.text(c2 + pad, body_y, sbody,
                fontsize=7.1, va="center", linespacing=1.22, zorder=3)

    arrow(ax, c2 + col_w * 0.5, 1.90, c2 + col_w * 0.5, 1.80, NAVY)
    arrow(ax, c2 + col_w * 0.5, 1.42, c2 + col_w * 0.5, 1.32, NAVY)
    arrow(ax, c2 + col_w * 0.5, 0.94, c2 + col_w * 0.5, 0.84, NAVY)

    # Inter-column arrows
    arrow(ax, c1 + col_w + 0.015, 2.06, c2 - 0.015, 2.06, RULE)
    arrow(ax, c2 + col_w + 0.015, 1.80, c3 - 0.015, 1.80, GREEN)
    arrow(ax, c2 + col_w + 0.015, 0.95, c3 - 0.015, 0.95, GOLD)

    # ---------------- Column (iii): How Each Part Was Proved ----------------
    card(ax, c3, 1.28, col_w, 0.99, GREEN, GREEN_BG, lw=1.0)
    ax.text(c3 + pad, 2.17, "Lean 4 Pure Kernel (100% Formal)",
            fontsize=7.5, weight="bold", color=GREEN, va="center", zorder=3)
    ax.text(c3 + pad, 2.01,
            f"{lc['main_lean']} of {lc['main_total']} main results (100%)",
            fontsize=7.4, weight="bold", color=INK, va="center", zorder=3)
    ax.text(c3 + pad, 1.86,
            f"{lc['all_lean']} of {lc['all_total']} formal statements",
            fontsize=7.1, color=INK, va="center", zorder=3)
    ax.text(c3 + pad, 1.71, "incl. Props. 25-26 (KMS n = 3, MDS n = 2)",
            fontsize=7.1, color=INK, va="center", zorder=3)
    ax.text(c3 + pad, 1.55,
            f"{lc['theorems']} of {lc['theorems']} library theorems verified",
            fontsize=7.1, color=INK, va="center", zorder=3)
    ax.text(c3 + pad, 1.39, "0 sorry; standard 3 axioms only",
            fontsize=7.1, color=MUTED, va="center", zorder=3)

    card(ax, c3, 0.62, col_w, 0.59, GOLD, AMBER_BG, lw=0.9)
    ax.text(c3 + pad, 1.11, "Independent Exact Replay",
            fontsize=7.5, weight="bold", color=AMBER_INK, va="center", zorder=3)
    ax.text(c3 + pad, 0.94, "compute.py: tables, plots, Props. 25-26",
            fontsize=7.1, color=INK, va="center", zorder=3)
    bc = brute_cases()
    n_brute_pairs = len(bc)
    n_brute_mats = sum(q ** (2 * n - 1) for q, n, _ in bc)
    ax.text(c3 + pad, 0.74, f"{n_brute_pairs} (q, n) brute-force cases\n({n_brute_mats:,} matrices), 0 floats",
            fontsize=7.0, color=MUTED, va="center", linespacing=1.18, zorder=3)

    # Flat borderless Unsettled block (strictly no outlined button pill)
    ax.add_patch(
        FancyBboxPatch(
            (c3, 0.05),
            col_w,
            0.50,
            boxstyle="round,pad=0.01,rounding_size=0.04",
            linewidth=0.0,
            facecolor=PANEL,
            zorder=2,
        )
    )
    ax.text(c3 + pad, 0.46, "Unsettled (open questions, Sec. 4)",
            fontsize=7.4, weight="bold", color=MUTED, va="center", zorder=3)
    ax.text(c3 + pad, 0.22,
            r"Average order of $\log_2 \phi(n, q)$, odd $q$;" + "\n"
            r"higher-order $T^m = I_n$ ($m \geq 3$);" + "\n"
            r"block-Toeplitz involutions over $\mathbb{F}_q$",
            fontsize=7.0, color=MUTED, va="center", linespacing=1.18, zorder=3)

    out_png = HERE / "discovery_architecture.png"
    fig.savefig(out_png, dpi=300, facecolor="white")
    plt.close(fig)

    out_log = HERE / "discovery_architecture.out"
    out_log.write_text(
        "discovery_architecture.png written at 7.14in x 2.60in, 300 DPI.\n"
        f"lean: main {lc['main_lean']}/{lc['main_total']}, "
        f"statements {lc['all_lean']}/{lc['all_total']}, library theorems {lc['theorems']}\n"
        f"replay: {n_brute_pairs} brute pairs, {n_brute_mats} matrices\n",
        encoding="utf-8",
    )
    print(f"Wrote {out_png} and {out_log}")


if __name__ == "__main__":
    main()
