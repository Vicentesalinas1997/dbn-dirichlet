#!/usr/bin/env python3
"""Plot sampled region-(a) minima and Arb error envelopes for D=3/4,5/6,1.

The sampled minima are diagnostics, not certificates.  Error curves are
outward-rounded Arb upper bounds on the enclosing box
[X,X+1] x [y0,D] for each time slab.

The parameter pairs and X values are read from the latest certified-pairs
table and its certificate files, so figures cannot silently retain an older
parameter search.
"""

from __future__ import annotations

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
from matplotlib.lines import Line2D


ROOT = Path(__file__).resolve().parent.parent
HERE = Path(__file__).resolve().parent
IMAGE_DIR = ROOT / "UPPER_BOUND_ON_THE_L_DIRICHLET_DE_BRUIJN_NEWMANN_CONSTANT-2" / "img"
OUTPUT_DIR = HERE / "output" / "D_region_a_comparison_plots"
CERTIFICATION_TABLE = HERE / "output" / "current_best_certification_v5" / "current_best_pairs_by_D_certification.csv"
CASE_KEYS = [(3, -3), (4, -4), (5, 5), (7, -7), (8, -8), (8, 8)]
CAPS = [("3/4", "3/4", "#2b6cb0"), ("5/6", "5/6", "#dd6b20"), ("1", "1", "#2f855a")]
TIME_NODES = 61
SIDE_POINTS = 20


def rational_arb(arb, text: str):
    q = Fraction(text)
    return arb(q.numerator) / q.denominator


def upward_float(value) -> float:
    return math.nextafter(float(value.upper()), math.inf)


def load_arb_module(m: int, d: int, x_text: str, t0: str, y0: str, dcap: str):
    config = {
        "m": str(m), "d": str(d), "X": x_text,
        "t0": str(float(Fraction(t0))), "y0": str(float(Fraction(y0))),
        "D_cap": dcap, "geometry_mode": "moving_strip", "M1": "1",
    }
    fd, name = tempfile.mkstemp(prefix=f"D_plot_m{m}_d{d}_", suffix=".json")
    os.close(fd)
    config_path = Path(name)
    config_path.write_text(json.dumps(config), encoding="utf-8")
    os.environ["POLYMATH_CONFIG"] = str(config_path)
    sys.path.insert(0, str(HERE))
    module_name = f"_plot_cert_m{m}_d{d}_{dcap.replace('/', '_')}"
    spec = importlib.util.spec_from_file_location(module_name, HERE / "04_certify_region_a.py")
    if spec is None or spec.loader is None:
        raise RuntimeError("Could not load the Arb error-bound implementation")
    module = importlib.util.module_from_spec(spec)
    sys.modules[module_name] = module
    spec.loader.exec_module(module)
    return module, config_path


def load_current_cases():
    """Read current certified pairs and the associated X/M data."""
    selected = {(m, d): {} for m, d in CASE_KEYS}
    with CERTIFICATION_TABLE.open(newline="", encoding="utf-8") as stream:
        for row in csv.DictReader(stream):
            key = (int(row["m"]), int(row["d"]))
            if key not in selected:
                continue
            selected[key][row["D"]] = row

    cases = []
    for (m, d), by_cap in selected.items():
        if set(by_cap) != {"3/4", "5/6", "1"}:
            raise RuntimeError(f"Missing certified D rows for (m,d)=({m},{d})")
        pairs = {(r["t0"], r["y0"]) for r in by_cap.values()}
        if len(pairs) != 1:
            raise RuntimeError(
                f"The three D rows for (m,d)=({m},{d}) use different parameter pairs; "
                "the comparison plot must be redesigned to show each pair separately."
            )
        t0_text, y0_text = next(iter(pairs))
        row = by_cap["1"]
        if row["status"] != "passed_all_regions":
            raise RuntimeError(f"The D=1 pair for (m,d)=({m},{d}) is not certified")
        cert_path = Path(row["certificate"])
        cert = json.loads(cert_path.read_text(encoding="utf-8"))
        if cert.get("status") == "passed_by_composition":
            parent_path = Path(cert.get("region_a_parent_certificate")
                               or cert["region_a"]["parent_certificate"])
            cert = json.loads(parent_path.read_text(encoding="utf-8"))
        if cert.get("status") != "passed":
            raise RuntimeError(f"Could not resolve a passed region-(a) certificate for (m,d)=({m},{d})")
        if cert.get("t0") and Fraction(str(cert["t0"])) != Fraction(t0_text):
            # A composed certificate may use a larger enclosing pair. Its X/M
            # data are still the source of the barrier location, while the
            # plotted function uses the selected target pair below.
            if (m, d) != (7, -7):
                raise RuntimeError(f"Certificate pair mismatch for (m,d)=({m},{d})")
        cases.append((m, d, t0_text, y0_text, str(cert["X"]), int(cert["M"])))
    return cases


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


def moving_boundary(x: float, dcap: float, t0: float, y0: float, t: float, n: int):
    delta = math.sqrt(dcap * dcap - y0 * y0 - 2 * t0)
    ylo = math.sqrt(y0 * y0 + 2 * (t0 - t))
    yhi = math.sqrt(dcap * dcap - 2 * t)
    u = np.linspace(0.0, 1.0, n + 1)
    xr = x + delta
    xs = np.concatenate((x + delta * u, np.full_like(u, xr), xr - delta * u, np.full_like(u, x)))
    ys = np.concatenate((np.full_like(u, ylo), ylo + (yhi - ylo) * u,
                         np.full_like(u, yhi), yhi - (yhi - ylo) * u))
    return xs, ys


def sampled_min_abs_f(xs, ys, t: float, m: int, parity: int, chi: np.ndarray, logs: np.ndarray) -> float:
    sp = (1.0 + ys[:, None] - 1j * xs[:, None]) / 2.0
    sm = (1.0 - ys[:, None] + 1j * xs[:, None]) / 2.0
    ap = alpha(sp, m, parity)
    am = alpha(sm, m, parity)
    sp_star = sp + (t / 2.0) * ap
    sm_star = sm + (t / 2.0) * am
    gamma = np.exp((t / 4.0) * (am * am - ap * ap) + log_m0(sm, m, parity) - log_m0(sp, m, parity))
    weights = chi[None, :] * np.exp((t / 4.0) * logs * logs)[None, :]
    first = np.sum(weights * np.exp(-sp_star * logs[None, :]), axis=1)
    second = np.sum(weights * np.exp(-sm_star * logs[None, :]), axis=1)
    return float(np.min(np.abs(first + gamma[:, 0] * second)))


def main() -> None:
    parser = __import__("argparse").ArgumentParser(description=__doc__)
    parser.add_argument("--time-nodes", type=int, default=TIME_NODES)
    parser.add_argument("--side-points", type=int, default=SIDE_POINTS)
    args = parser.parse_args()
    if args.time_nodes < 3 or args.side_points < 4:
        parser.error("Use at least 3 time nodes and 4 boundary samples per side")

    from flint import arb, ctx
    ctx.prec = 256
    IMAGE_DIR.mkdir(parents=True, exist_ok=True)
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    summary = []

    for m, d, t0_text, y0_text, x_text, certified_M in load_current_cases():
        M = math.floor(math.sqrt(m * (float(x_text) + math.pi * float(Fraction(t0_text)) / 4) / (4 * math.pi)))
        if M != certified_M:
            raise ArithmeticError(f"Certificate has M={certified_M}, but current pair gives M={M} for (m,d)=({m},{d})")
        for cap_text, cap_label, _ in CAPS:
            if Fraction(y0_text) ** 2 + 2 * Fraction(t0_text) >= Fraction(cap_text) ** 2:
                raise ArithmeticError(f"The selected parameters do not fit D={cap_text}")

        # The character values are periodic, so only the first M weights are needed.
        parity = 0 if d > 0 else 1
        if d == -3:
            chi_lookup = [0, 1, -1]
        else:
            # Use the existing exact character table generator.
            sys.path.insert(0, str(HERE))
            from quadratic_characters import character_values
            chi_lookup = [0] + [int(v) for v in character_values(d, m - 1)]
        chi = np.asarray([chi_lookup[n % m] for n in range(1, M + 1)], dtype=float)
        logs = np.log(np.arange(1, M + 1, dtype=float))
        t0 = float(Fraction(t0_text))
        y0 = float(Fraction(y0_text))
        # The finite sum is evaluated with a fixed truncation only after
        # checking that M remains constant on the full D=1 moving region;
        # this is the largest of the three plotted domains.
        width_max = math.sqrt(1.0 - y0 * y0 - 2.0 * t0)
        M_lo = math.floor(math.sqrt(m * float(x_text) / (4 * math.pi)))
        M_hi = math.floor(math.sqrt(m * (float(x_text) + width_max + math.pi * t0 / 4) / (4 * math.pi)))
        if (M_lo, M_hi) != (M, M):
            raise ArithmeticError(f"M varies on the plotted region for (m,d)=({m},{d}): {M_lo}..{M_hi}")
        time_values = np.linspace(0.0, t0, args.time_nodes)

        fig, (ax_min, ax_err) = plt.subplots(2, 1, figsize=(7.5, 6.4), sharex=True,
                                               gridspec_kw={"height_ratios": [1.15, 1]},
                                               constrained_layout=True)
        case_rows = []
        for cap_text, cap_label, color in CAPS:
            dcap = float(Fraction(cap_text))
            minima = []
            for tval in time_values:
                bx, by = moving_boundary(float(x_text), dcap, t0, y0, float(tval), args.side_points)
                minima.append(sampled_min_abs_f(bx, by, float(tval), m, parity, chi, logs))

            module, config_path = load_arb_module(m, d, x_text, t0_text, y0_text, cap_text)
            try:
                xa = arb(x_text)
                ya = rational_arb(arb, y0_text)
                t0a = rational_arb(arb, t0_text)
                ab, ec = [], []
                for j in range(args.time_nodes - 1):
                    tlo = t0a * j / (args.time_nodes - 1)
                    thi = t0a * (j + 1) / (args.time_nodes - 1)
                    ab.append(upward_float(module.error_ab_cell(xa, ya, tlo, thi, M)))
                    ec.append(upward_float(module.error_c_uniform_y(xa, ya, tlo, arb(cap_text))))
            finally:
                config_path.unlink(missing_ok=True)
                os.environ.pop("POLYMATH_CONFIG", None)

            ax_min.plot(time_values, minima, color=color, lw=1.35, label=rf"$D={cap_label}$")
            step_times = time_values
            ax_err.step(step_times, ab + [ab[-1]], where="post", color=color, lw=1.15)
            ax_err.step(step_times, ec + [ec[-1]], where="post", color=color, lw=1.15,
                        linestyle="--")

            csv_path = OUTPUT_DIR / f"minimum_error_m{m}_d{d}_D{cap_label.replace('/', '_')}.csv"
            with csv_path.open("w", newline="", encoding="utf-8") as stream:
                writer = csv.writer(stream)
                writer.writerow(["t", "sampled_boundary_min_abs_f", "arb_eA_plus_eB_upper", "arb_eC_upper"])
                for i, tval in enumerate(time_values):
                    ix = min(i, len(ab) - 1)
                    writer.writerow([f"{tval:.17g}", f"{minima[i]:.17g}", f"{ab[ix]:.17g}", f"{ec[ix]:.17g}"])
            case_rows.append((cap_label, minima, ab, ec))
            summary.append({
                "m": m, "d": d, "D": cap_text, "X": x_text,
                "t0": t0_text, "y0": y0_text, "M": M,
                "sampled_minimum_over_time": min(minima),
                "max_eAB_upper": max(ab), "max_eC_upper": max(ec),
                "time_nodes": args.time_nodes, "boundary_samples_per_side": args.side_points + 1,
                "figure": f"Minimum_ft_region_a_m{m}_d{d}_D_comparison.png",
                "csv": csv_path.name,
            })

        ax_min.set_ylabel(r"sampled boundary minimum of $|f_{t,M}^L|$")
        lambda_text = str(Fraction(t0_text) + Fraction(y0_text) ** 2 / 2)
        ax_min.set_title(rf"Region (a), $(m,d)=({m},{d})$, $t_0={t0_text}$, $y_0={y0_text}$, $\lambda={float(Fraction(lambda_text)):.6f}$")
        ax_min.grid(True, alpha=0.28)
        ax_min.legend(frameon=False, ncol=3, fontsize="small")
        ax_err.set_yscale("log")
        ax_err.set_xlabel(r"time $t$")
        ax_err.set_ylabel("Arb upper bounds")
        ax_err.grid(True, which="both", alpha=0.28)
        ax_err.legend(handles=[
            Line2D([], [], color="black", lw=1.15, linestyle="-", label=r"$e_A+e_B$"),
            Line2D([], [], color="black", lw=1.15, linestyle="--", label=r"$e_{C,0}$"),
        ], frameon=False, ncol=2, fontsize="small", loc="upper right")
        fig_path = IMAGE_DIR / f"Minimum_ft_region_a_m{m}_d{d}_D_comparison.png"
        fig.savefig(fig_path, dpi=240)
        plt.close(fig)
        mins = [min(row[1]) for row in case_rows]
        print(f"Saved {fig_path.name}: pair=({t0_text},{y0_text}), M={M}, sampled minima for D=.75,5/6,1 = " + ", ".join(f"{v:.6g}" for v in mins))

    summary_path = OUTPUT_DIR / "D_region_a_plot_summary.csv"
    with summary_path.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(summary[0]))
        writer.writeheader()
        writer.writerows(summary)
    print(f"Summary: {summary_path}")


if __name__ == "__main__":
    main()
