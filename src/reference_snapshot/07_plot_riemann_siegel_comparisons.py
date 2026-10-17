#!/usr/bin/env python3
"""Plot the selected character's Riemann--Siegel comparison CSVs.

Run 03_region_a.gp with RUN_RIEMANN_SIEGEL_COMPARISONS=1 first. The direct
heat-integral samples are diagnostics, not rigorous certificates.
"""

from __future__ import annotations

import csv
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


HERE = Path(__file__).resolve().parent
CONFIG = json.loads((HERE / "output" / "selected_candidate.json").read_text())
M = int(CONFIG["m"])
D = int(CONFIG["d"])
TAG = f"m{M}_d{D}"
DATA_DIR = HERE / "output" / f"riemann_siegel_comparison_{TAG}"
FIGURE_DIR = HERE / "output" / "figures"


def load_data(number: int, range_name: str) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    path = DATA_DIR / f"figure{number}_{TAG}_{range_name}.csv"
    if not path.exists():
        raise FileNotFoundError(
            f"Missing {path}. Enable RUN_RIEMANN_SIEGEL_COMPARISONS in "
            "03_region_a.gp and rerun the PARI/GP program."
        )
    with path.open("r", newline="", encoding="utf-8") as handle:
        rows = list(csv.DictReader(handle))
    if not rows:
        raise ValueError(f"The data file is empty: {path}")
    x = np.asarray([float(row["x"]) for row in rows])
    f_abs = np.asarray([float(row["ft_abs"]) for row in rows])
    h_abs = np.asarray([float(row["Ht_over_Bt_abs"]) for row in rows])
    order = np.argsort(x)
    return x[order], f_abs[order], h_abs[order]


def make_figure(number: int, y: float, t: float) -> Path:
    FIGURE_DIR.mkdir(parents=True, exist_ok=True)
    panels = (load_data(number, "small"), load_data(number, "large"))
    fig, axes = plt.subplots(1, 2, figsize=(12.5, 4.8), constrained_layout=True)
    fig.suptitle(
        rf"Riemann--Siegel approximation for $m={M}$, $d={D}$ "
        rf"($y={y:g},\ t={t:g}$)", fontsize=14
    )
    ranges = (r"$1000\leq x\leq1030$", r"$10^6\leq x\leq10^6+30$")
    for ax, (x, f_abs, h_abs), limits in zip(axes, panels, ranges):
        ax.plot(x, h_abs, color="#202020", linewidth=1.45,
                marker="+" if x[0] > 10_000 else None, markersize=5,
                label=r"$|H_t^L(x+iy)|/|B_t^L(x+iy)|$")
        ax.plot(x, f_abs, color="#777777", linestyle=":", linewidth=2.1,
                label=r"$|f_t^L(x+iy)|$")
        ax.set_title(limits)
        ax.set_xlabel(r"$x$")
        ax.set_ylabel("Absolute value")
        ax.grid(True, color="0.87", linewidth=0.6)
        ax.legend(frameon=True, fontsize=8)
    stem = f"Fig{number}_Replication_Lm_{M}_d{D}"
    for extension in ("png", "pdf", "svg"):
        fig.savefig(FIGURE_DIR / f"{stem}.{extension}", dpi=260,
                    bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {FIGURE_DIR / (stem + '.png')}")
    return FIGURE_DIR / f"{stem}.png"


def main() -> None:
    make_figure(5, 0.9, 0.1)
    make_figure(6, 0.0, 0.3)


if __name__ == "__main__":
    main()
