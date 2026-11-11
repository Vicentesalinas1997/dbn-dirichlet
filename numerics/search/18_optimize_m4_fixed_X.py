#!/usr/bin/env python3
"""Adaptive local search in (t0,y0), with the retained m=4 X fixed.

Every trial is screened by the existing region-(b)/(c) routines in
15_refine_best_pairs_by_D.py. Passing a screen is exploratory, never an
interval certificate. The CSV is append-only and can be resumed.
"""
from __future__ import annotations

import argparse
import csv
import importlib.util
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
NUMERICS = HERE.parent
sys.path.insert(0, str(HERE))
import screening_core as core

spec = importlib.util.spec_from_file_location("local_refine", HERE / "15_refine_best_pairs_by_D.py")
local = importlib.util.module_from_spec(spec)
assert spec and spec.loader
spec.loader.exec_module(local)

CASE = "D1_m4_d-4"
PARAMETERS = NUMERICS / "inputs" / "paper_parameters.json"
FIELDS = ["evaluation", "t0", "y0", "lambda", "X_fixed", "status", "reason",
          "region_b_bottom_margin", "region_b_top_margin", "region_c_margin", "P"]


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--max-evaluations", type=int, default=500)
    p.add_argument("--step", type=float, default=.01)
    p.add_argument("--min-step", type=float, default=.0001)
    p.add_argument("--D", choices=["1", "3/4"], default="1")
    p.add_argument("--P", type=int, default=10)
    p.add_argument("--max-sum", type=int, default=250000)
    p.add_argument("--block-ratio", type=float, default=1.08)
    p.add_argument("--tail-margin-target", type=float, default=.02)
    p.add_argument("--time-limit", type=float, default=0, help="seconds; 0 means unlimited")
    p.add_argument("--resume", action="store_true")
    a = p.parse_args()
    if a.max_evaluations < 1 or not 0 < a.min_step <= a.step or a.P < 2:
        p.error("require max-evaluations >= 1, 0 < min-step <= step, and P >= 2")

    cfg = json.loads(PARAMETERS.read_text())["cases"][CASE]
    X = cfg["X"]                         # preserve exact decimal input
    x_float = float(X)
    seed_t, seed_y = Fraction(cfg["t0"]), Fraction(cfg["y0"])
    seed_lam = seed_t + seed_y**2 / 2
    D = float(Fraction(a.D))
    out = a.output
    out.parent.mkdir(parents=True, exist_ok=True)
    if out.exists() and not a.resume:
        p.error(f"{out} exists; choose a new file or pass --resume")
    if a.resume and out.exists():
        rows = list(csv.DictReader(out.open(newline="", encoding="utf-8")))
        if any(r["X_fixed"] != X or r["D"] != a.D for r in rows):
            p.error("resume file has a different fixed X or D")
        seen = {(round(float(r["t0"]), 12), round(float(r["y0"]), 12)) for r in rows}
        feasible = [r for r in rows if r["status"] == "screen_pass"]
        best = min(feasible, key=lambda r: float(r["lambda"])) if feasible else None
    else:
        rows, seen, best = [], set(), None

    k0 = math.floor(math.sqrt(4 * x_float / (4 * math.pi)))
    core.configure(4, -4, x_float, max_sum=a.max_sum, max_character_index=2 * k0)
    step = a.step
    directions = [(dt, dy) for dt in (-1, 0, 1) for dy in (-1, 0, 1) if (dt, dy) != (0, 0)]
    start = time.monotonic()
    next_eval = len(rows) + 1

    def checkpoint() -> None:
        with out.open("w", newline="", encoding="utf-8") as f:
            writer = csv.DictWriter(f, fieldnames=FIELDS + ["D"])
            writer.writeheader(); writer.writerows(rows)

    def evaluate(t: float, y: float) -> dict:
        lam = t + y*y/2
        row = dict(evaluation=next_eval, t0=f"{t:.10f}", y0=f"{y:.10f}",
                   **{"lambda": f"{lam:.12g}"}, X_fixed=X, D=a.D,
                   status="pending", reason="")
        if not (0 < t < .5 and 0 < y < D and lam < D*D/2):
            row.update(status="screen_fail", reason="outside parameter domain or D cap")
        else:
            checked = local.check_candidate(4, -4, x_float, t, y, D, a.P,
                                             a.block_ratio, a.tail_margin_target)
            if checked is None:
                row.update(status="screen_fail", reason="existing finite-block or tail screen failed")
            else:
                row.update(status="screen_pass", reason="regions (b),(c) exploratory screen only",
                           region_b_bottom_margin=checked["first_block_bottom_margin"],
                           region_b_top_margin=checked["first_block_top_margin_D"],
                           region_c_margin=checked["tail_margin"], P=checked["P"])
        seen.add((round(t, 12), round(y, 12)))
        rows.append(row)
        checkpoint()
        return row

    if not rows:
        evaluate(float(seed_t), float(seed_y))
        best = rows[-1] if rows[-1]["status"] == "screen_pass" else None
    while len(rows) < a.max_evaluations and step >= a.min_step:
        center = best or {"t0": str(seed_t), "y0": str(seed_y), "lambda": str(seed_lam)}
        ct, cy, clam = (float(Fraction(center[k])) for k in ("t0", "y0", "lambda"))
        trials = []
        # Include diagonal and compensated moves; keep only lower lambda trials.
        for dt, dy in directions:
            t, y = round(ct + dt*step, 10), round(cy + dy*step, 10)
            if (round(t, 12), round(y, 12)) not in seen and t + y*y/2 < clam - 1e-13:
                trials.append((t + y*y/2, t, y))
        trials.sort()
        improved = False
        for _, t, y in trials:
            if len(rows) >= a.max_evaluations or (a.time_limit and time.monotonic()-start >= a.time_limit):
                break
            evaluate(t, y); next_eval += 1
            r = rows[-1]
            if r["status"] == "screen_pass" and (best is None or float(r["lambda"]) < float(best["lambda"])):
                best, improved = r, True
                break
        if not improved:
            step /= 2
        if a.time_limit and time.monotonic()-start >= a.time_limit:
            break

    checkpoint()
    summary = {"case": CASE, "X_fixed": X, "D": a.D, "evaluations": len(rows),
               "best_screened_pair": best, "retained_seed": {"t0": str(seed_t), "y0": str(seed_y), "lambda": str(seed_lam)},
               "status": "exploratory_only", "elapsed_seconds": round(time.monotonic()-start, 3),
               "csv": str(out)}
    out.with_suffix(".summary.json").write_text(json.dumps(summary, indent=2)+"\n")
    print(json.dumps(summary, indent=2))

if __name__ == "__main__":
    main()
