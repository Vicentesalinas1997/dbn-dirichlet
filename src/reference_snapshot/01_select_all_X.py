#!/usr/bin/env python3
"""Search the Platt window for every real primitive character up to a cutoff.

This is an exploratory grid search followed by local refinement, not an
interval proof that the returned point is the continuous global maximizer.
The output is one row per fundamental discriminant d (so some conductors m
have two rows).
"""

from __future__ import annotations

import argparse
from collections import Counter
import csv
import json
import math
from pathlib import Path

try:
    import numpy as np
except ImportError as exc:  # pragma: no cover
    raise SystemExit("NumPy is required: python -m pip install numpy") from exc

from quadratic_characters import fundamental_discriminants, kronecker, parity_a


HERE = Path(__file__).resolve().parent
OUT = HERE / "output"


def primes_up_to_count(count: int) -> list[int]:
    primes: list[int] = []
    candidate = 2
    while len(primes) < count:
        if all(candidate % p for p in primes if p * p <= candidate):
            primes.append(candidate)
        candidate += 1
    return primes


def platt_window(m: int, d: int) -> tuple[float, float, float, float]:
    A = 7.5 if parity_a(d) == 0 else 3.75
    h = max(1.0e8 / m, 200.0 + A * 1.0e7 / m)
    width = 100.0 + 4500.0 / m
    return h, width, 2.0 * h - width, 2.0 * h


def log_product_values(xs, primes: list[int], d: int):
    total = np.zeros_like(xs, dtype=np.float64)
    for p in primes:
        chi = kronecker(d, p)
        if chi == 0:
            continue
        denom = 1.0 - 2.0 * chi * np.cos(0.5 * xs * math.log(p)) / p + 1.0 / (p * p)
        total -= 0.5 * np.log(denom)
    return total


def golden_maximum(f, left: float, right: float, iterations: int = 72) -> float:
    ratio = (math.sqrt(5.0) - 1.0) / 2.0
    x1, x2 = right - ratio * (right - left), left + ratio * (right - left)
    f1, f2 = f(x1), f(x2)
    for _ in range(iterations):
        if f1 < f2:
            left, x1, f1 = x1, x2, f2
            x2 = left + ratio * (right - left)
            f2 = f(x2)
        else:
            right, x2, f2 = x2, x1, f1
            x1 = right - ratio * (right - left)
            f1 = f(x1)
    return 0.5 * (left + right)


def select_one(m: int, d: int, primes: list[int], grid_step: float) -> dict[str, object]:
    h, width, xlo, xhi = platt_window(m, d)
    nintervals = max(1, math.ceil(width / grid_step))
    xs = np.linspace(xlo, xhi, nintervals + 1, dtype=np.float64)
    ys = log_product_values(xs, primes, d)
    j = int(np.argmax(ys))
    candidates = [(xlo, float(log_product_values(np.array([xlo]), primes, d)[0])),
                  (xhi, float(log_product_values(np.array([xhi]), primes, d)[0]))]
    if 0 < j < nintervals:
        f = lambda x: float(log_product_values(np.array([x]), primes, d)[0])
        xr = golden_maximum(f, float(xs[j - 1]), float(xs[j + 1]))
        candidates.append((xr, f(xr)))
    xstar, logstar = max(candidates, key=lambda item: item[1])
    chi_parity = "even" if parity_a(d) == 0 else "odd"
    return {
        "m": m,
        "d": d,
        "parity_a": parity_a(d),
        "parity": chi_parity,
        "h_m": h,
        "Delta_m": width,
        "X_lo": xlo,
        "X_hi": xhi,
        "r": len(primes),
        "grid_step": width / nintervals,
        "grid_points": len(xs),
        "X_star_candidate": format(xstar, ".15f"),
        "log_abs_ep": format(logstar, ".16e"),
        "abs_ep": format(math.exp(logstar), ".16e"),
        "status": "exploratory grid maximum with one local refinement; not an interval certificate",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-m", type=int, default=400000)
    parser.add_argument("--min-m", type=int, default=3)
    parser.add_argument("--r", type=int, default=20)
    parser.add_argument("--grid-step", type=float, default=0.5)
    parser.add_argument("--output", type=Path, default=OUT / "X_candidates_all.csv")
    parser.add_argument("--progress-every", type=int, default=5000)
    parser.add_argument("--summary-only", action="store_true",
                        help="rebuild the JSON summary from an existing complete CSV")
    args = parser.parse_args()
    if not 3 <= args.min_m <= args.max_m <= 400000 or args.r < 1 or args.grid_step <= 0:
        parser.error("require 3 <= min-m <= max-m <= 400000, r >= 1, and grid-step > 0")

    primes = primes_up_to_count(args.r)
    if args.summary_only:
        if not args.output.exists():
            parser.error(f"missing {args.output}")
        with args.output.open(newline="", encoding="utf-8") as stream:
            rows = list(csv.DictReader(stream))
        counts = Counter(int(row["m"]) for row in rows)
        summary = {
            "conductors_in_requested_interval": [args.min_m, args.max_m],
            "character_rows": len(rows),
            "conductors_with_two_real_primitive_characters": sum(
                count == 2 for count in counts.values()
            ),
            "r": args.r,
            "grid_step_max": args.grid_step,
            "primes": primes,
            "output_csv": str(args.output),
            "status": "exploratory X candidates; no global-maximum interval proof",
        }
        summary_path = args.output.with_name(args.output.stem + "_summary.json")
        summary_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        print(json.dumps(summary, indent=2))
        return
    rows = []
    for idx, (m, d) in enumerate(fundamental_discriminants(args.max_m), 1):
        if m < args.min_m:
            continue
        rows.append(select_one(m, d, primes, args.grid_step))
        if args.progress_every and idx % args.progress_every == 0:
            print(f"processed {idx} characters; latest conductor={m}, d={d}", flush=True)

    args.output.parent.mkdir(parents=True, exist_ok=True)
    fields = list(rows[0]) if rows else ["m", "d"]
    with args.output.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields)
        writer.writeheader()
        writer.writerows(rows)
    summary = {
        "conductors_in_requested_interval": [args.min_m, args.max_m],
        "character_rows": len(rows),
        "conductors_with_two_real_primitive_characters": sum(
            count == 2 for count in Counter(int(row["m"]) for row in rows).values()
        ),
        "r": args.r,
        "grid_step_max": args.grid_step,
        "primes": primes,
        "output_csv": str(args.output),
        "status": "exploratory X candidates; no global-maximum interval proof",
    }
    summary_path = args.output.with_name(args.output.stem + "_summary.json")
    summary_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
