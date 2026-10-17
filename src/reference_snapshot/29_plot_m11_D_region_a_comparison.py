#!/usr/bin/env python3
"""Compute the sampled region-(a) comparison for the certified m=11 pair.

The cap D=3/4 is excluded for this pair by q=y0^2+2*t0>D^2, so only the
admissible caps 5/6 and 1 are plotted. The D=3/4 entry uses the trivial cap.
Sampled minima are diagnostics; the interval certificates remain the proof.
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

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent
PROJECT = ROOT.parent / "UPPER_BOUND_ON_THE_L_DIRICHLET_DE_BRUIJN_NEWMANN_CONSTANT-2"
OUT = ROOT / "output" / "m11_D_region_a_comparison"
CERT = ROOT / "output/m3_97_full_certificates/m11_d-11/arb_certification_m11_d-11/certificate_m11_d-11_all.json"
CAPS = [("5/6", "5/6", "#dd6b20"), ("1", "1", "#2f855a")]
N_TIME = 61
N_SIDE = 20


def outward_float(value) -> float:
    return math.nextafter(float(value.upper()), math.inf)


def arb_module(m: int, d: int, x: str, t0: str, y0: str, cap: str):
    config = {"m": str(m), "d": str(d), "X": x, "t0": t0, "y0": y0,
              "D_cap": cap, "geometry_mode": "moving_strip", "M1": "314182"}
    fd, temp_name = tempfile.mkstemp(prefix="m11_D_region_a_", suffix=".json")
    os.close(fd)
    config_path = Path(temp_name)
    config_path.write_text(json.dumps(config), encoding="utf-8")
    os.environ["POLYMATH_CONFIG"] = str(config_path)
    sys.path.insert(0, str(ROOT))
    name = f"_m11_D_plot_{cap.replace('/', '_')}"
    spec = importlib.util.spec_from_file_location(name, ROOT / "04_certify_region_a.py")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module, config_path


def main() -> None:
    from flint import arb, ctx
    from quadratic_characters import character_values
    sys.path.insert(0, str(ROOT))
    plotter = __import__("14_plot_D_region_a_comparison")
    ctx.prec = 256
    report = json.loads(CERT.read_text(encoding="utf-8"))
    m, d = int(report["m"]), int(report["d"])
    x = str(report["X"])
    t_text, y_text = str(report["t0"]), str(report["y0"])
    t_exact, y_exact = Fraction(t_text), Fraction(y_text)
    q = y_exact*y_exact + 2*t_exact
    if q >= Fraction(5, 6)**2:
        raise ValueError("The certified pair is not admissible for D=5/6.")
    M = int(report["M"])
    OUT.mkdir(parents=True, exist_ok=True)
    chi_lookup = [0] + [int(v) for v in character_values(d, m - 1)]
    chi = np.asarray([chi_lookup[n % m] for n in range(1, M + 1)], dtype=float)
    logs = np.log(np.arange(1, M + 1, dtype=float))
    t0, y0, xval = float(t_exact), float(y_exact), float(x)
    times = np.linspace(0.0, t0, N_TIME)
    fig, (ax_min, ax_err) = plt.subplots(
        2, 1, figsize=(7.5, 6.4), sharex=True,
        gridspec_kw={"height_ratios": [1.15, 1]}, constrained_layout=True)
    summary = []

    for cap_text, label, color in CAPS:
        cap = float(Fraction(cap_text))
        sampled_minima = []
        for time in times:
            xs, ys = [], []
            u = np.linspace(0.0, 1.0, N_SIDE + 1)
            width = math.sqrt(cap*cap - y0*y0 - 2*t0)
            y_lower = math.sqrt(y0*y0 + 2*(t0-time))
            y_upper = math.sqrt(cap*cap - 2*time)
            x_right = xval + width
            xs.extend(xval + width*u); ys.extend(np.full_like(u, y_lower))
            xs.extend(np.full_like(u, x_right)); ys.extend(y_lower + (y_upper-y_lower)*u)
            xs.extend(x_right - width*u); ys.extend(np.full_like(u, y_upper))
            xs.extend(np.full_like(u, xval)); ys.extend(y_upper - (y_upper-y_lower)*u)
            sampled_minima.append(
                plotter.sampled_min_abs_f(np.asarray(xs), np.asarray(ys), float(time), m, 1, chi, logs))

        module, config_path = arb_module(m, d, x, t_text, y_text, cap_text)
        try:
            xa = arb(x)
            ya = arb(y_exact.numerator) / y_exact.denominator
            ta = arb(t_exact.numerator) / t_exact.denominator
            eab, ec = [], []
            for j in range(N_TIME - 1):
                lo = ta * j / (N_TIME - 1)
                hi = ta * (j + 1) / (N_TIME - 1)
                eab.append(outward_float(module.error_ab_cell(xa, ya, lo, hi, M)))
                ec.append(outward_float(module.error_c_uniform_y(xa, ya, ta, arb(cap_text))))
        finally:
            config_path.unlink(missing_ok=True)
            os.environ.pop("POLYMATH_CONFIG", None)

        ax_min.plot(times, sampled_minima, color=color, lw=1.4, label=rf"$D={label}$")
        ax_err.step(times, eab + [eab[-1]], where="post", color=color, lw=1.2)
        ax_err.step(times, ec + [ec[-1]], where="post", color=color, lw=1.2, ls="--")
        summary.append({
            "m": m, "d": d, "D": cap_text, "X": x, "t0": t_text, "y0": y_text,
            "q": str(q), "lambda": str(t_exact + y_exact*y_exact/2), "M": M,
            "sampled_minimum_over_time": min(sampled_minima),
            "max_eAB_upper": max(eab), "max_eC_upper": max(ec),
            "time_nodes": N_TIME, "boundary_points_per_side": N_SIDE + 1,
        })
        with (OUT / f"m11_D_{cap_text.replace('/', '_')}.csv").open("w", newline="", encoding="utf-8") as stream:
            writer = csv.writer(stream)
            writer.writerow(["t", "sampled_boundary_min_abs_f", "arb_eAB_upper", "arb_eC_upper"])
            for i, time in enumerate(times):
                k = min(i, N_TIME - 2)
                writer.writerow([f"{time:.17g}", f"{sampled_minima[i]:.17g}", f"{eab[k]:.17g}", f"{ec[k]:.17g}"])

    ax_min.set_ylabel(r"sampled boundary minimum of $|f_{t,M}^L|$")
    ax_min.set_title(r"Region (a), $(m,d)=(11,-11)$, $t_0=7/25$, $y_0=11/100$")
    ax_min.grid(True, alpha=.28); ax_min.legend(frameon=False, ncol=2)
    ax_err.set_yscale("log"); ax_err.set_xlabel(r"time $t$")
    ax_err.set_ylabel("Arb upper bounds"); ax_err.grid(True, which="both", alpha=.28)
    from matplotlib.lines import Line2D
    ax_err.legend(handles=[Line2D([], [], color="black", lw=1.2, ls="-", label=r"$e_A+e_B$"),
                           Line2D([], [], color="black", lw=1.2, ls="--", label=r"$e_{C,0}$")],
                  frameon=False, ncol=2)
    (OUT).mkdir(parents=True, exist_ok=True)
    with (OUT / "summary.csv").open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(summary[0]))
        writer.writeheader(); writer.writerows(summary)
    PROJECT.joinpath("img").mkdir(parents=True, exist_ok=True)
    fig.savefig(PROJECT / "img" / "Minimum_ft_region_a_m11_d-11_D_comparison.png", dpi=240)
    plt.close(fig)
    for row in summary:
        print(row)
    print(PROJECT / "img" / "Minimum_ft_region_a_m11_d-11_D_comparison.png")


if __name__ == "__main__":
    main()
