#!/usr/bin/env python3
"""Create updated region-(a) |f_t^L| plots for the six retuned cases.

The sampled minimum is a floating-point diagnostic on the boundary of the
retuned enclosing box [X,X+1] x [y0,1].  The two error curves are evaluated
with Arb and rounded upward; on each time interval they bound e_A+e_B and
e_C, respectively, throughout the enclosing box by the monotonicity stated
in the manuscript.

Run from this directory in a Python environment with python-flint, NumPy,
and Matplotlib. On the current workstation, where Matplotlib is supplied by
the bundled Python runtime, use:
    PYTHONPATH=../codigosfinales/.venv-arb/lib/python3.12/site-packages \
      /Users/vicentesalinas/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/bin/python3 \
      10_plot_retuned_region_a.py
"""

from __future__ import annotations

import argparse
import csv
import importlib.util
import json
import math
import os
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np
from flint import arb, ctx


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
IMAGE_DIR = ROOT / "UPPER_BOUND_ON_THE_L_DIRICHLET_DE_BRUIJN_NEWMANN_CONSTANT-2" / "img"
OUTPUT_DIR = HERE / "output" / "retuned_region_a_plots"
CONFIG_DIR = HERE / "output" / "candidate_runs"

# (conductor, fundamental discriminant, t0, y0), with the exact values in
# the revised numerical section. X is read from the corresponding saved run.
CASES = [
    (3, -3, "5311/20000", "49/400"),
    (4, -4, "5131/20000", "233/2000"),
    (5, 5, "1351/5000", "267/2000"),
    (7, -7, "1079/4000", "3/20"),
    (8, -8, "5111/20000", "251/2000"),
    (8, 8, "5111/20000", "251/2000"),
]


def rational_arb(text: str) -> arb:
    value = Fraction(text)
    return arb(value.numerator) / value.denominator


def upper_float(value: arb) -> float:
    """Convert an Arb upper endpoint to a safely upward-rounded float."""
    endpoint = float(value.upper())
    return math.nextafter(endpoint, math.inf)


def load_base(case: tuple[int, int, str, str], x_text: str):
    m, d, t0, y0 = case
    config = {
        # 04_certify_region_a.py parses these two fields through float(); the
        # Arb calls below still use the exact rational strings from CASES.
        "m": str(m), "d": str(d), "X": x_text,
        "t0": format(float(Fraction(t0)), ".17g"),
        "y0": format(float(Fraction(y0)), ".17g"),
        "M1": "1", "geometry_mode": "fixed_box",
    }
    fd, config_name = tempfile.mkstemp(prefix=f"plot_m{m}_d{d}_", suffix=".json")
    os.close(fd)
    config_path = Path(config_name)
    config_path.write_text(json.dumps(config), encoding="utf-8")
    os.environ["POLYMATH_CONFIG"] = str(config_path)
    sys.path.insert(0, str(HERE))
    module_name = f"_region_a_base_m{m}_d{d}"
    spec = importlib.util.spec_from_file_location(module_name, HERE / "04_certify_region_a.py")
    if spec is None or spec.loader is None:
        raise RuntimeError("Could not load the existing Arb error-bound implementation.")
    module = importlib.util.module_from_spec(spec)
    sys.modules[module_name] = module
    spec.loader.exec_module(module)
    return module, config_path


def log_m0(s: np.ndarray, m: int, parity: int) -> np.ndarray:
    w = s + parity
    return (
        0.5 * math.log(2 * math.pi)
        + 0.5 * w * math.log(m / math.pi)
        + 0.5 * (w - 1) * np.log(w / 2)
        - 0.5 * w
    )


def alpha(s: np.ndarray, m: int, parity: int) -> np.ndarray:
    w = s + parity
    return 0.5 * np.log(m * w / (2 * math.pi)) - 0.5 / w


def boundary_points(x: float, y0: float, side_points: int) -> tuple[np.ndarray, np.ndarray]:
    u = np.linspace(0.0, 1.0, side_points + 1)
    height = 1.0 - y0
    xs = np.concatenate((x + u, np.full_like(u, x + 1), x + 1 - u, np.full_like(u, x)))
    ys = np.concatenate((np.full_like(u, y0), y0 + height * u, np.ones_like(u), 1 - height * u))
    return xs, ys


def sampled_boundary_minimum(
    xs: np.ndarray,
    ys: np.ndarray,
    t: float,
    m: int,
    parity: int,
    chi: np.ndarray,
    logs: np.ndarray,
) -> float:
    sp = (1.0 + ys[:, None] - 1j * xs[:, None]) / 2.0
    sm = (1.0 - ys[:, None] + 1j * xs[:, None]) / 2.0
    ap = alpha(sp, m, parity)
    am = alpha(sm, m, parity)
    sp_star = sp + (t / 2.0) * ap
    sm_star = sm + (t / 2.0) * am
    gamma = np.exp(
        (t / 4.0) * (am * am - ap * ap)
        + log_m0(sm, m, parity) - log_m0(sp, m, parity)
    )
    b = np.exp((t / 4.0) * logs * logs)
    weights = chi[None, :] * b[None, :]
    first = np.sum(weights * np.exp(-sp_star * logs[None, :]), axis=1)
    second = np.sum(weights * np.exp(-sm_star * logs[None, :]), axis=1)
    return float(np.min(np.abs(first + gamma[:, 0] * second)))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--time-nodes", type=int, default=81)
    parser.add_argument("--side-points", type=int, default=32)
    args = parser.parse_args()
    if args.time_nodes < 3 or args.side_points < 4:
        parser.error("Use at least 3 time nodes and 4 boundary points per side.")

    ctx.prec = 256
    IMAGE_DIR.mkdir(parents=True, exist_ok=True)
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    summary_rows: list[dict[str, str]] = []

    for case in CASES:
        m, d, t0_text, y0_text = case
        candidate_path = CONFIG_DIR / f"candidate_m{m}_d{d}.json"
        if not candidate_path.exists():
            raise FileNotFoundError(f"Missing saved X location: {candidate_path}")
        candidate = json.loads(candidate_path.read_text(encoding="utf-8"))
        x_text = str(candidate["X"])
        base, config_path = load_base(case, x_text)
        try:
            t0 = Fraction(t0_text)
            y0 = float(Fraction(y0_text))
            x = float(x_text)
            truncation = math.floor(math.sqrt(m * (x + math.pi * float(t0) / 4) / (4 * math.pi)))
            if truncation != 3989:
                raise ArithmeticError(f"Expected M=3989 for (m,d)=({m},{d}); got {truncation}.")

            chi = np.asarray([base.CHI_LOOKUP[n % m] for n in range(1, truncation + 1)], dtype=float)
            logs = np.log(np.arange(1, truncation + 1, dtype=float))
            xs, ys = boundary_points(x, y0, args.side_points)
            t_values = np.linspace(0.0, float(t0), args.time_nodes)
            sample_minima: list[float] = []
            for t_value in t_values:
                sample_minima.append(
                    sampled_boundary_minimum(xs, ys, float(t_value), m, base.PARITY_A, chi, logs)
                )

            # On each time slab, the fixed-M Arb cell bound controls e_A+e_B
            # over the full box; e_C is decreasing in t and y, so use its
            # upper bound at the earliest time and the lowest y-coordinate.
            eab_steps: list[float] = []
            ec_steps: list[float] = []
            x_arb = arb(x_text)
            y_arb = rational_arb(y0_text)
            for j in range(args.time_nodes - 1):
                t_left = rational_arb(t0_text) * j / (args.time_nodes - 1)
                t_right = rational_arb(t0_text) * (j + 1) / (args.time_nodes - 1)
                eab = base.error_ab_cell(x_arb, y_arb, t_left, t_right, truncation)
                ec = base.error_c_uniform_y(x_arb, y_arb, t_left)
                eab_steps.append(upper_float(eab))
                ec_steps.append(upper_float(ec))

            # Close the step curves at the last sampled time.
            eab_plot = eab_steps + [eab_steps[-1]]
            ec_plot = ec_steps + [ec_steps[-1]]
            data_path = OUTPUT_DIR / f"minimum_error_m{m}_d{d}.csv"
            with data_path.open("w", newline="", encoding="utf-8") as stream:
                writer = csv.writer(stream)
                writer.writerow(["t", "sampled_boundary_min_abs_f", "arb_eA_plus_eB_upper", "arb_eC_upper"])
                for i, t_value in enumerate(t_values):
                    j = min(i, args.time_nodes - 2)
                    writer.writerow([
                        f"{t_value:.17g}", f"{sample_minima[i]:.17g}",
                        f"{eab_plot[i]:.17g}", f"{ec_plot[i]:.17g}",
                    ])

            fig, (ax_min, ax_err) = plt.subplots(
                2, 1, figsize=(7.2, 6.1), sharex=True,
                gridspec_kw={"height_ratios": [1.15, 1]}, constrained_layout=True,
            )
            ax_min.plot(t_values, sample_minima, color="#245b8f", linewidth=1.25)
            ax_min.set_ylabel(r"sampled boundary minimum of $|f_{t,M}^L|$")
            ax_min.set_title(
                rf"Region (a), $(m,d)=({m},{d})$, $t_0={t0_text}$, $y_0={y0_text}$"
            )
            ax_min.grid(True, alpha=0.28)
            ax_err.step(t_values, eab_plot, where="post", color="#245b8f", linewidth=1.2,
                        label=r"Arb upper bound for $e_A+e_B$")
            ax_err.step(t_values, ec_plot, where="post", color="#b23b35", linewidth=1.2,
                        linestyle="--", label=r"Arb upper bound for $e_{C,0}$")
            ax_err.plot(t_values, sample_minima, color="0.28", linewidth=0.9,
                        linestyle=":", label=r"sampled $min |f_{t,M}^L|$")
            ax_err.set_yscale("log")
            ax_err.set_xlabel(r"time $t$")
            ax_err.set_ylabel("minimum and error bounds")
            ax_err.grid(True, which="both", alpha=0.28)
            ax_err.legend(frameon=False, fontsize="small")
            fig_path = IMAGE_DIR / f"Minimum_ft_region_a_m{m}_d{d}.png"
            fig.savefig(fig_path, dpi=240)
            plt.close(fig)

            summary_rows.append({
                "m": str(m), "d": str(d), "X": x_text,
                "t0": t0_text, "y0": y0_text, "M": str(truncation),
                "time_nodes": str(args.time_nodes), "boundary_points_per_side": str(args.side_points + 1),
                "sampled_minimum_over_all_times": f"{min(sample_minima):.17g}",
                "maximum_eAB_upper": f"{max(eab_steps):.17g}",
                "maximum_eC_upper": f"{max(ec_steps):.17g}",
                "figure": fig_path.name, "data": data_path.name,
            })
            print(
                f"Saved {fig_path.name}: M={truncation}, sampled min={min(sample_minima):.6g}, "
                f"max eAB<={max(eab_steps):.3g}, max eC<={max(ec_steps):.3g}"
            )
        finally:
            config_path.unlink(missing_ok=True)
            os.environ.pop("POLYMATH_CONFIG", None)

    summary_path = OUTPUT_DIR / "retuned_region_a_plot_summary.csv"
    with summary_path.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(summary_rows[0]))
        writer.writeheader()
        writer.writerows(summary_rows)
    print(f"Summary data: {summary_path}")


if __name__ == "__main__":
    main()
