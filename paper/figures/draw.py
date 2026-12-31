"""Draw the page-one graphic and the capacity-ratio figure from the formulas in the paper."""
from __future__ import annotations

from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.patches import FancyArrowPatch, Rectangle

OUT = Path(__file__).resolve().parent
BLUE, ORANGE, INK, MUTED, GRID = "#0B5FA5", "#C25508", "#14213D", "#5B6577", "#D9DEE6"

plt.rcParams.update({
    "font.family": "DejaVu Sans", "mathtext.fontset": "dejavusans", "font.size": 10,
    "axes.edgecolor": MUTED, "axes.labelcolor": INK, "text.color": INK,
    "xtick.color": INK, "ytick.color": INK, "axes.linewidth": 0.8,
    "axes.spines.top": False, "axes.spines.right": False,
})


def write(x):
    return 3 * x + 2


def upper(x):
    return 2 * x + 2 + np.minimum(x, 1)


def lower(x):
    return 2 * x + 2 + np.where(x <= 1, x, np.maximum(1, x - 1))


def ratio_axes(ax, size: float) -> None:
    left, right = np.linspace(0.25, 2, 400), np.linspace(2, 4, 400)
    lo, hi = write(right) / lower(right), write(right) / upper(right)
    ax.axhline(1, color=MUTED, lw=0.8, ls=(0, (3, 3)))
    ax.fill_between(right, lo, hi, color=BLUE, alpha=0.16, lw=0)
    ax.plot(right, hi, color=BLUE, lw=1.3)
    ax.plot(right, lo, color=BLUE, lw=1.3)
    ax.plot(left, write(left) / upper(left), color=BLUE, lw=2.4)
    ax.plot([2], [8 / 7], "o", color=BLUE, ms=7, mec="white", mew=1.4)
    ax.annotate(r"$8/7$ at $\rho=2$", (2, 8 / 7), xytext=(1.02, 1.185), fontsize=size,
                arrowprops=dict(arrowstyle="-", color=MUTED, lw=0.8, shrinkB=4))
    ax.text(3.12, 1.145, "only bracketed", fontsize=size, ha="center")
    ax.set_xlim(0.25, 4)
    ax.set_ylim(0.97, 1.30)
    ax.set_xticks([1, 2, 3, 4])
    ax.set_yticks([1, 1.1, 1.2, 1.3])
    ax.grid(axis="y", color=GRID, lw=0.6)
    ax.set_axisbelow(True)
    ax.set_xlabel(r"shape exponent $\rho$, where $r=d^{\rho+o(1)}$", fontsize=size)
    ax.tick_params(labelsize=size)


def body_figure() -> None:
    fig, ax = plt.subplots(figsize=(4.6, 2.2))
    ratio_axes(ax, 9.5)
    ax.set_ylabel("capacity with erasing\n/ capacity without", fontsize=9.5)
    fig.tight_layout(pad=0.4)
    fig.savefig(OUT / "fig_gain.png", dpi=320)
    plt.close(fig)


def hero() -> None:
    fig = plt.figure(figsize=(10.8, 2.65))
    grid = fig.add_gridspec(1, 3, width_ratios=[1.02, 1, 1], left=0.012, right=0.992,
                            bottom=0.205, top=0.875, wspace=0.27)
    size = 10

    ax = fig.add_subplot(grid[0])
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 6)
    ax.axis("off")
    ax.set_title("Causal gates on one matrix", fontsize=11, fontweight="bold")
    rng = np.random.default_rng(3)
    cells = rng.uniform(0.08, 0.5, size=(6, 4))
    for i in range(6):
        for j in range(4):
            ax.add_patch(Rectangle((4.0 + 0.6 * j, 1.5 + 0.6 * i), 0.55, 0.55, color=BLUE,
                                   alpha=cells[i, j], lw=0))
    ax.text(5.2, 5.35, r"$S_t\in\mathbb{R}^{r\times d}$", ha="center", fontsize=size)
    ax.text(1.55, 3.95, "pair $(k_t,v_t)$", ha="center", fontsize=size)
    ax.text(1.55, 2.95, "gates see all\npairs so far", ha="center", va="center", fontsize=9)
    ax.add_patch(FancyArrowPatch((2.95, 3.3), (3.8, 3.3), arrowstyle="-|>", mutation_scale=12,
                                 color=INK, lw=1.2))
    ax.add_patch(FancyArrowPatch((6.6, 3.3), (7.45, 3.3), arrowstyle="-|>", mutation_scale=12,
                                 color=INK, lw=1.2))
    ax.text(8.75, 3.3, "recall\nevery $v_i$\nfrom $k_i$", ha="center", va="center", fontsize=size)
    ax.text(5.0, 0.42, r"$S_t=S_{t-1}(I-b_t\,k_tk_t^\top)+w_t\,v_tk_t^\top$", ha="center",
            fontsize=size)

    ax = fig.add_subplot(grid[1])
    x = np.linspace(0.25, 4, 600)
    ax.plot(x, (x + 1) / write(x), color=ORANGE, lw=2.4)
    past = x >= 2
    ax.plot(x[~past], (x[~past] + 1) / upper(x[~past]), color=BLUE, lw=2.4)
    ax.fill_between(x[past], (x[past] + 1) / lower(x[past]), (x[past] + 1) / upper(x[past]),
                    color=BLUE, alpha=0.16, lw=0)
    ax.plot(x[past], (x[past] + 1) / upper(x[past]), color=BLUE, lw=1.3)
    ax.plot(x[past], (x[past] + 1) / lower(x[past]), color=BLUE, lw=1.3)
    ax.text(1.5, 0.449, "erase and write", fontsize=size, ha="center")
    ax.text(2.0, 0.352, "write only", fontsize=size, ha="center")
    ax.set_xlim(0.25, 4)
    ax.set_ylim(0.33, 0.47)
    ax.set_xticks([1, 2, 3, 4])
    ax.set_yticks([0.35, 0.40, 0.45])
    ax.grid(axis="y", color=GRID, lw=0.6)
    ax.set_axisbelow(True)
    ax.set_xlabel(r"shape exponent $\rho$, where $r=d^{\rho+o(1)}$", fontsize=size)
    ax.set_title(r"Capacity $\times\,\log(rd)/(rd)$", fontsize=11, fontweight="bold")

    ax = fig.add_subplot(grid[2])
    ratio_axes(ax, size)
    ax.set_title("Gain from erasing", fontsize=11, fontweight="bold")
    fig.savefig(OUT / "hero_graphic.png", dpi=300)
    plt.close(fig)


if __name__ == "__main__":
    body_figure()
    hero()
