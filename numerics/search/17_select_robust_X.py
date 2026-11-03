#!/usr/bin/env python3
"""Polymath-style robust barrier-location search for small conductors.

This is a floating-point candidate search, not a certificate.  It scans
barrier starts X below the Platt limit, ranks three-point Euler-product
minima, then ranks those candidates by the three-point minimum of |f_0^L|
at the chosen ordinate D.  The best candidates are also passed through the
existing first-region-(b)-block and far-tail screen.
"""

from __future__ import annotations

import argparse
import cmath
import csv
import importlib.util
import math
from pathlib import Path

import numpy as np

from quadratic_characters import character_values, fundamental_discriminants, kronecker

HERE = Path(__file__).resolve().parent
OUT = HERE / "output"


def primes_up_to_count(count: int) -> list[int]:
    result: list[int] = []
    n = 2
    while len(result) < count:
        if all(n % p for p in result if p * p <= n):
            result.append(n)
        n += 1
    return result


def log_euler_product(xs: np.ndarray, d: int, primes: list[int], sigma: float) -> np.ndarray:
    """Log absolute value of prod_p (1-chi(p)p^(-sigma+ix/2))^(-1)."""
    total = np.zeros_like(xs, dtype=np.float64)
    for p in primes:
        chi = kronecker(d, p)
        if chi == 0:
            continue
        p_sigma = p ** (-sigma)
        denom = 1.0 - 2.0 * chi * p_sigma * np.cos(0.5 * xs * math.log(p)) + p_sigma**2
        total -= 0.5 * np.log(denom)
    return total


def log_m0(s: complex, m: int, a: int) -> complex:
    return (0.5 * (s + a) * math.log(m / math.pi)
            + 0.5 * math.log(2.0 * math.pi)
            + 0.5 * (s + a - 1.0) * cmath.log((s + a) / 2.0)
            - 0.5 * (s + a))


def f0_value(x: float, y: float, m: int, d: int, chi: np.ndarray,
             logn: np.ndarray) -> complex:
    """Direct floating-point evaluation of the finite-sum main term f_0^L."""
    M = math.floor(math.sqrt(m * x / (4.0 * math.pi)))
    logs = logn[:M]
    values = chi[:M]
    s_plus = complex((1.0 + y) / 2.0, -x / 2.0)
    s_minus = complex((1.0 - y) / 2.0, x / 2.0)
    first = np.sum(values * np.exp(-s_plus * logs))
    second = np.sum(values * np.exp(-s_minus * logs))
    a = 0 if d > 0 else 1
    gamma = cmath.exp(log_m0(s_minus, m, a) - log_m0(s_plus, m, a))
    return complex(first + gamma * second)


def three_point_score(center: float, m: int, d: int, D: float,
                      primes: list[int], char: np.ndarray,
                      logn: np.ndarray) -> tuple[float, float]:
    xs = (center - 0.5, center, center + 0.5)
    sigma = (1.0 + D) / 2.0
    ep_min = min(math.exp(float(log_euler_product(np.array([x]), d, primes, sigma)[0]))
                 for x in xs)
    f_min = min(abs(f0_value(x, D, m, d, char, logn)) for x in xs)
    return ep_min, f_min


def local_peaks(scores: np.ndarray, xs: np.ndarray, count: int,
                separation: float) -> list[float]:
    is_peak = np.ones(len(scores), dtype=bool)
    is_peak[1:-1] = ((scores[1:-1] >= scores[:-2])
                     & (scores[1:-1] >= scores[2:]))
    inds = np.flatnonzero(is_peak)
    inds = sorted(inds, key=lambda i: float(scores[i]), reverse=True)
    chosen: list[float] = []
    for i in inds:
        x = float(xs[i])
        if all(abs(x - old) >= separation for old in chosen):
            chosen.append(x)
            if len(chosen) >= count:
                break
    return chosen


def refinement_centers(center: float, xmin: float, x_cap: float):
    """Keep the refined barrier start X=center-1/2 inside the height window."""
    fine = np.arange(center - 0.5, center + 0.5001, 0.05)
    return fine[(fine >= xmin + 0.5) & (fine <= x_cap + 0.5)]


def region_b_screen(m: int, d: int, X: float, t0: float, y0: float,
                     D: float, P: int, block_ratio: float,
                     max_sum: int) -> dict[str, object]:
    """Run the existing exploratory first b-block and c-tail screen."""
    import screening_core as core

    module_path = HERE / "15_refine_best_pairs_by_D.py"
    spec = importlib.util.spec_from_file_location("refine_candidates", module_path)
    assert spec and spec.loader
    refine = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(refine)

    K = math.floor(math.sqrt(m * X / (4.0 * math.pi)))
    Mhi = max(K, math.floor(K * block_ratio))
    divisor_scale = math.prod(p for p in core.primes_at_most(P) if m % p)
    core.configure(m, d, X, max_sum=max_sum,
                   max_character_index=divisor_scale * Mhi)
    prod = core.product(t0, y0, P)
    tail = core.choose_tail(t0, y0, prod, margin_target=0.0)
    if tail is None or not tail["monotone"] or tail["margin"] <= 0:
        return {"pass": False, "failure": "far-tail screen",
                "tail_margin": "none" if tail is None else tail["margin"]}
    while True:
        top = refine.top_at_D(t0, D, prod, K, Mhi)
        if top["margin"] <= 0:
            return {"pass": False, "failure": "upper-edge screen",
                    "top_margin_D": top["margin"], "Mlo": K, "Mhi": Mhi,
                    "tail_margin": tail["margin"]}
        bottom = core.bottom(t0, y0, P, K, Mhi, prod)
        if bottom["margin"] > 0:
            return {"pass": True, "failure": "", "Mlo": K, "Mhi": Mhi,
                    "top_margin_D": top["margin"],
                    "bottom_margin": bottom["margin"],
                    "tail_margin": tail["margin"], "tail_M1": tail["M1"]}
        if Mhi == K:
            return {"pass": False, "failure": "lower-edge convolution screen",
                    "Mlo": K, "Mhi": K,
                    "top_margin_D": top["margin"],
                    "bottom_margin": bottom["margin"],
                    "tail_margin": tail["margin"], "tail_M1": tail["M1"]}
        Mhi = max(K, (K + Mhi) // 2)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-m", type=int, default=3)
    parser.add_argument("--max-m", type=int, default=11)
    parser.add_argument("--D", type=float, default=0.75)
    parser.add_argument("--t0", type=float, default=0.24)
    parser.add_argument("--y0", type=float, default=0.09)
    parser.add_argument("--search-width", type=float, default=10000.0,
                        help="expanded search width below the Platt upper limit")
    parser.add_argument("--grid-step", type=float, default=0.5)
    parser.add_argument("--euler-primes", type=int, default=29,
                        help="number of initial primes in the Euler-product heuristic (29 matches the Polymath search)")
    parser.add_argument("--b-euler-cutoff", type=int, default=11,
                        help="prime cutoff used by the region-(b) screen")
    parser.add_argument("--shortlist", type=int, default=80)
    parser.add_argument("--f-refine-count", type=int, default=12)
    parser.add_argument("--output", type=Path,
                        default=OUT / "robust_X_D_3_4_m3_11.csv")
    parser.add_argument("--x-csv", type=Path, default=OUT / "X_candidates_all.csv")
    args = parser.parse_args()
    if not (3 <= args.min_m <= args.max_m <= 400000):
        parser.error("require 3 <= min-m <= max-m <= 400000")
    if not (0 < args.D <= 1 and 0 < args.t0 < 0.5 and 0 < args.y0 < args.D):
        parser.error("require 0 < y0 < D <= 1 and 0 < t0 < 1/2")

    x_rows = list(csv.DictReader(args.x_csv.open(newline="")))
    x_by_character = {(int(r["m"]), int(r["d"])): r for r in x_rows}
    chars = [(m, d) for m, d in fundamental_discriminants(args.max_m)
             if args.min_m <= m <= args.max_m]
    primes = primes_up_to_count(args.euler_primes)
    all_rows: list[dict[str, object]] = []

    for m, d in chars:
        meta = x_by_character[(m, d)]
        h = float(meta["h_m"])
        x_cap = 2.0 * h
        xmin = max(480.0, x_cap - args.search_width)
        starts = np.arange(xmin, x_cap + args.grid_step * 0.25,
                           args.grid_step, dtype=np.float64)
        centers = starts + 0.5
        sigma = (1.0 + args.D) / 2.0
        ep_left = log_euler_product(centers - 0.5, d, primes, sigma)
        ep_mid = log_euler_product(centers, d, primes, sigma)
        ep_right = log_euler_product(centers + 0.5, d, primes, sigma)
        robust_log_ep = np.minimum(np.minimum(ep_left, ep_mid), ep_right)
        peaks = local_peaks(robust_log_ep, centers, args.shortlist, 2.0)

        max_M = math.ceil(math.sqrt(m * (x_cap + 1.0) / (4.0 * math.pi)))
        char = character_values(d, max_M)
        logn = np.log(np.arange(1, max_M + 1, dtype=np.float64))
        scored: list[dict[str, object]] = []
        for center in peaks:
            # Refine the robust Euler score locally, then evaluate f_0^L at
            # the same three points, as in the two-stage Polymath heuristic.
            fine = refinement_centers(center, xmin, x_cap)
            if len(fine) == 0:
                continue
            l = log_euler_product(fine - 0.5, d, primes, sigma)
            c = log_euler_product(fine, d, primes, sigma)
            r = log_euler_product(fine + 0.5, d, primes, sigma)
            fine_score = np.minimum(np.minimum(l, c), r)
            center = float(fine[int(np.argmax(fine_score))])
            xs = (center - 0.5, center, center + 0.5)
            ep_min, f_min = three_point_score(center, m, d, args.D,
                                               primes, char, logn)
            scored.append({"center": center, "X": center - 0.5,
                           "robust_euler_min": ep_min,
                           "robust_f0_min": f_min,
                           "sample_X": ";".join(f"{x:.12f}" for x in xs)})
        scored.sort(key=lambda r: float(r["robust_f0_min"]), reverse=True)

        passing: dict[str, object] | None = None
        selected_rank = ""
        for rank, item in enumerate(scored[:args.f_refine_count], 1):
            screen = region_b_screen(m, d, float(item["X"]), args.t0,
                                     args.y0, args.D, args.b_euler_cutoff,
                                     1.08, 250000)
            item["b_c_screen_pass"] = screen["pass"]
            item["screen_failure"] = screen["failure"]
            item.update({f"screen_{k}": v for k, v in screen.items() if k != "pass"})
            if screen["pass"]:
                if passing is None:
                    passing = item
                    selected_rank = str(rank)
            all_rows.append({"m": m, "d": d, "D": args.D, "P": args.b_euler_cutoff,
                             "t0": args.t0, "y0": args.y0,
                             "lambda": args.t0 + args.y0**2 / 2,
                             "candidate_rank_by_f0": rank, **item})
        print(f"m={m}, d={d}: searched X in [{xmin:.3f}, {x_cap:.3f}], "
              f"{len(starts)} grid points; best robust Euler minimum="
              f"{math.exp(max(robust_log_ep)):.6g}; "
              f"best three-point |f0|={float(scored[0]['robust_f0_min']):.6g}; "
              f"first b/c-screen pass rank={selected_rank or 'none'}",
              flush=True)

    args.output.parent.mkdir(parents=True, exist_ok=True)
    fields = sorted({key for row in all_rows for key in row})
    with args.output.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields)
        writer.writeheader()
        writer.writerows(all_rows)
    print(f"Wrote {args.output}")


if __name__ == "__main__":
    main()
