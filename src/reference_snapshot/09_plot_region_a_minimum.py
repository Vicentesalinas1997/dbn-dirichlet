#!/usr/bin/env python3
"""Plot sampled region-(a) minima and Arb-certified error envelopes vs time.

Run after output/gp_region_a_full_boundary_time contains all seven GP outputs:
    ../codigosfinales/.venv-arb/bin/python 09_plot_region_a_minimum.py
The six PNG files are saved in the manuscript's img directory.
"""

from __future__ import annotations

import csv
from collections import defaultdict
from pathlib import Path

import matplotlib.pyplot as plt


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
DATA_DIR = HERE / "output" / "gp_region_a_full_boundary_time"
IMAGE_DIR = ROOT / "UPPER_BOUND_ON_THE_L_DIRICHLET_DE_BRUIJN_NEWMANN_CONSTANT-2" / "img"
CASES = [(3, -3), (4, -4), (5, 5), (7, -7), (8, -8), (8, 8), (22440, -22440)]


def gp_float(value: str) -> float:
    """Parse PARI/GP numbers, including its spaced ``1.23 E-4`` format."""
    return float("".join(value.split()))


def arb_upper(value: str) -> float:
    """Return the outward upper endpoint of a python-flint Arb CSV entry."""
    body = value.strip().strip("[]")
    center, radius = body.split("+/-", maxsplit=1)
    return gp_float(center) + gp_float(radius)


def load_rows(m: int, d: int) -> dict[int, list[tuple[float, float, float, float]]]:
    path = DATA_DIR / f"boundary_time_m{m}_d{d}.csv"
    if not path.exists():
        raise FileNotFoundError(f"Missing GP boundary data: {path}")
    arb_path = (
        HERE
        / "output"
        / f"arb_certification_m{m}_d{d}"
        / "region_a_arb_certificate.csv"
    )
    if not arb_path.exists():
        raise FileNotFoundError(f"Missing Arb region-(a) certificate: {arb_path}")
    with arb_path.open(newline="", encoding="utf-8") as stream:
        certified = {
            (int(row["M"]), int(row["j"])): (
                arb_upper(row["eAB_upper"]),
                arb_upper(row["eC_upper"]),
            )
            for row in csv.DictReader(stream)
        }
    by_m: dict[int, list[tuple[float, float, float, float]]] = defaultdict(list)
    with path.open(newline="", encoding="utf-8") as stream:
        for row in csv.DictReader(stream):
            key = (int(row["M"]), int(row["j"]))
            if key not in certified:
                raise ValueError(f"No matching Arb interval for GP row {key} in {path}")
            eab, ec = certified[key]
            by_m[int(row["M"])].append(
                (
                    gp_float(row["t"]),
                    gp_float(row["min_abs_f"]),
                    eab,
                    ec,
                )
            )
    if not by_m:
        raise ValueError(f"No boundary rows in {path}")
    for values in by_m.values():
        values.sort()
    return by_m


def main() -> None:
    IMAGE_DIR.mkdir(parents=True, exist_ok=True)
    for m, d in CASES:
        by_m = load_rows(m, d)
        fig, (ax_min, ax_err) = plt.subplots(
            2,
            1,
            figsize=(7.2, 6.2),
            sharex=True,
            gridspec_kw={"height_ratios": [1.25, 1]},
            constrained_layout=True,
        )
        for truncation, values in sorted(by_m.items()):
            times, minima, eab, ec = zip(*values)
            label = rf"$M={truncation}$" if len(by_m) > 1 else None
            ax_min.plot(
                times,
                minima,
                marker=".",
                markersize=3.0,
                linewidth=1.0,
                label=label,
            )
            # These are interval envelopes: e_A+e_B is bounded over the
            # complete fixed-M stripe, while e_C is evaluated at each cell's
            # left endpoint and is conservative since it decreases in time.
            ax_err.step(
                times,
                eab,
                where="post",
                linewidth=1.15,
                label=rf"Arb $e_A+e_B$, $M={truncation}$" if len(by_m) > 1 else r"Arb $e_A+e_B$",
            )
            ax_err.step(
                times,
                ec,
                where="post",
                linewidth=1.15,
                linestyle="--",
                label=rf"Arb $e_{C,0}$, $M={truncation}$" if len(by_m) > 1 else r"Arb $e_{C,0}$",
            )
            # Put |f| on the same logarithmic scale as the error envelopes so
            # the plot directly shows their size relative to the main term.
            ax_err.plot(times, minima, color="0.35", alpha=0.65, linewidth=0.9,
                        linestyle=":", label=r"sampled $\min |f_{t,M}^L|$")
        ax_min.set_ylabel(r"sampled boundary minimum of $|f_{t,M}^L|$")
        ax_min.set_title(rf"Region (a): $m={m}$, $d={d}$")
        ax_min.grid(True, alpha=0.28)
        if len(by_m) > 1:
            ax_min.legend(frameon=False, ncols=2)
        ax_err.set_xlabel(r"time $t$")
        ax_err.set_ylabel("error bounds and minimum")
        ax_err.set_yscale("log")
        ax_err.grid(True, which="both", alpha=0.28)
        ax_err.legend(frameon=False, ncols=2, fontsize="small")
        output = IMAGE_DIR / f"Minimum_ft_region_a_m{m}_d{d}.png"
        fig.savefig(output, dpi=220)
        plt.close(fig)
        print(f"Saved {output} ({sum(map(len, by_m.values()))} time-node samples; M={','.join(map(str, sorted(by_m)))})")


if __name__ == "__main__":
    main()
