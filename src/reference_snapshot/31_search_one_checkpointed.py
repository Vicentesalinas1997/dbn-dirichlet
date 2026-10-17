#!/usr/bin/env python3
"""Bounded, isolated parameter search for one real primitive character and D.

All calculations in this script are exploratory floating-point filters.
The sequential batch driver separately runs PARI/GP and Arb certificates.
"""

from __future__ import annotations

import argparse
import csv
from fractions import Fraction
import importlib.util
import json
import math
from pathlib import Path
import time

import screening_core as core

HERE = Path(__file__).resolve().parent


def atomic_json(path: Path, value: object) -> None:
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")
    temporary.replace(path)


def full_b_screen(refiner, t: float, y: float, D: float, P: int,
                  M1: int, ratio: float = 1.08) -> dict:
    """Check every finite block, subdividing unsuccessful blocks down to M=Mlo."""
    prod = core.product(t, y, P)
    low = core.K
    count = splits = 0
    min_bottom = min_top = math.inf
    while low <= M1:
        high = min(M1, max(low, math.floor(low * ratio)))
        while True:
            top = refiner.top_at_D(t, D, prod, low, high)
            bottom = core.bottom(t, y, P, low, high, prod)
            if top["margin"] > 0 and bottom["margin"] > 0:
                break
            if high == low:
                return {"passed": False, "failed_M": low,
                        "bottom_margin": bottom["margin"], "top_margin": top["margin"],
                        "blocks": count, "splits": splits}
            high = max(low, (low + high) // 2)
            splits += 1
        min_bottom = min(min_bottom, bottom["margin"])
        min_top = min(min_top, top["margin"])
        low = high + 1
        count += 1
        if count > 10000:
            return {"passed": False, "reason": "finite block budget exceeded"}
    return {"passed": True, "blocks": count, "splits": splits,
            "minimum_bottom_margin": min_bottom, "minimum_top_margin": min_top}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    job = json.loads(args.input.read_text())
    started = time.monotonic()
    spec = importlib.util.spec_from_file_location("local_refiner", HERE / "15_refine_best_pairs_by_D.py")
    refiner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(refiner)
    m, d = int(job["m"]), int(job["d"])
    D_label, D = job["D"], float(Fraction(job["D"]))
    xrow, seed = job["x_row"], job["seed"]
    options = {"P": 5, "P_override": None, "P_menu": [5, 7],
               "max_sum": 200000, "block_ratio": 1.08,
               "t_step": 0.005, "y_step": 0.005,
               "t_radius": 0.04, "y_extra": 0.03,
               "max_seed_excess": 0.08, "tail_margin_target": 0.02}
    xmap = {(m, d): xrow["X_star_candidate"]}
    refiner.initialize_worker(xmap, {(m, d): seed}, D_label, D, options)
    coarse = refiner.refine_one(xrow)
    result = {"m": m, "d": d, "D": D_label, "X": xrow["X_star_candidate"],
              "status": "searching", "arithmetic": "ordinary floating point; not a certificate",
              "coarse_search": coarse, "candidates": [], "full_b_trials": []}
    atomic_json(args.output, result)
    fine = None
    if coarse and coarse.get("lambda"):
        new_seed = {**coarse, "lambda_L": coarse["lambda"]}
        options.update(t_step=0.0025, y_step=0.0025, t_radius=0.01, y_extra=0.015)
        refiner.initialize_worker(xmap, {(m, d): new_seed}, D_label, D, options)
        fine = refiner.refine_one(xrow)
        result["fine_search"] = fine
        atomic_json(args.output, result)

    viable = [r for r in (fine, coarse, seed) if r and r.get("t0") and r.get("y0")]
    if not viable:
        result.update(status="no_candidate_found_in_finite_search", elapsed_seconds=time.monotonic()-started)
        atomic_json(args.output, result)
        print(f"m={m}, d={d}, D={D_label}: no candidate in the finite mesh", flush=True)
        return

    # Use the same finite head as the Arb lower-edge verifier. The complete
    # character residue table is inexpensive in this conductor range.
    X = float(xrow["X_star_candidate"])
    core.configure(m, d, X, max_sum=200000, max_character_index=m-1)
    pairs = set()
    for r in viable:
        t, y = Fraction(str(r["t0"])), Fraction(str(r["y0"]))
        # Nearby, slightly less aggressive alternatives survive small margins
        # or an initial-block screen that failed farther along region (b).
        for dt in (Fraction(0), Fraction(1, 400), Fraction(1, 200), Fraction(1, 100)):
            for dy in (Fraction(0), Fraction(1, 400), Fraction(1, 200), Fraction(1, 100), Fraction(1, 50)):
                tt, yy = t + dt, y + dy
                if 0 < tt < Fraction(1, 2) and 0 < yy < Fraction(D_label) and tt + yy*yy/2 < Fraction(D_label)**2/2:
                    pairs.add((tt, yy))
    ordered = sorted(pairs, key=lambda p: (p[0]+p[1]**2/2, p))
    preferred_P = int((fine or coarse or seed).get("P", 5) or 5)
    P_menu = list(dict.fromkeys((preferred_P, 5, 7)))
    full_trials = 0
    for tt, yy in ordered:
        for P in P_menu:
            checked = refiner.check_candidate(m, d, X, float(tt), float(yy), D, P, 1.08, 0.02)
            if checked is None:
                continue
            if int(checked["tail_M1"]) > int(job.get("max_tail_M1", 20000000)):
                result.setdefault("skipped_large_tails", []).append(
                    {"t0": str(tt), "y0": str(yy), "P": P, "M1": checked["tail_M1"]})
                continue
            full_trials += 1
            b = full_b_screen(refiner, float(tt), float(yy), D, P, int(checked["tail_M1"]))
            result["full_b_trials"].append({"t0": str(tt), "y0": str(yy), "P": P, **b})
            if b["passed"]:
                lam = tt + yy**2/2
                row = {"m": str(m), "d": str(d), "D": D_label,
                       "t0": str(tt), "y0": str(yy), "lambda": str(lam),
                       "X_candidate": xrow["X_star_candidate"],
                       **checked, "P": P,
                       "full_b_status": "all finite blocks passed exploratory floating-point screens",
                       "arithmetic_status": "candidate only; PARI/GP and Arb verification still required"}
                result["candidates"].append(row)
            atomic_json(args.output, result)
            if len(result["candidates"]) >= 3 or full_trials >= 24:
                break
        if len(result["candidates"]) >= 3 or full_trials >= 24:
            break
    result.update(status="candidates_found" if result["candidates"] else "no_full_b_candidate_found_in_finite_search",
                  elapsed_seconds=time.monotonic()-started)
    atomic_json(args.output, result)
    print(f"m={m}, d={d}, D={D_label}: {len(result['candidates'])} full-b screened candidates; "
          f"elapsed {result['elapsed_seconds']:.1f}s", flush=True)


if __name__ == "__main__":
    main()
