#!/usr/bin/env python3
"""Find (t0,y0) screening candidates for each X row.

The initial b-block and the c-tail use floating-point majorants. This script
does not check region (a), all finite b-blocks, or interval enclosures. A row
is therefore a screening candidate and must not be reported as a proved
upper bound until the GP/Arb checks also pass.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import csv
import json
import math
import os
from pathlib import Path

import screening_core as core

HERE = Path(__file__).resolve().parent
DEFAULT_X = HERE / "output" / "X_candidates_all.csv"
DEFAULT_PAIRS = [
    (0.15, 0.05), (0.20, 0.05), (0.20, 0.10), (0.24, 0.08),
    (0.25, 0.10), (0.26, 0.10), (0.2776, 0.1165), (0.28, 0.10),
    (0.30, 0.10), (0.32, 0.10), (0.35, 0.10), (0.35, 0.20),
    (0.40, 0.10), (0.40, 0.20), (0.40, 0.30), (0.45, 0.10),
    (0.45, 0.20), (0.48, 0.05), (0.48, 0.10), (0.49, 0.05),
    (0.499, 0.01),
]
_WORKER_OPTIONS: dict[str, object] = {}


def candidate_pairs(path: Path | None) -> list[tuple[float, float]]:
    if path is None:
        pairs = DEFAULT_PAIRS
    else:
        raw = json.loads(path.read_text(encoding="utf-8"))
        pairs = [(float(row[0]), float(row[1])) for row in raw]
    pairs = [(t, y) for t, y in pairs
             if 0 < t < 0.5 and 0 < y < 1 and t + y * y / 2 < 0.5
             and y <= math.sqrt(max(0.0, 1 - 2 * t))]
    return sorted(set(pairs), key=lambda pair: (pair[0] + pair[1] ** 2 / 2, pair))


def full_b_screen(t: float, y: float, P: int, prod, K: int, M1: int,
                  block_ratio: float, max_blocks: int):
    low = K
    min_bottom, min_top = math.inf, math.inf
    blocks = 0
    while low <= M1:
        if blocks >= max_blocks:
            return dict(passed=False, blocks=blocks, min_bottom=min_bottom,
                        min_top=min_top, reason="block limit reached")
        high = min(M1, max(low, math.floor(low * block_ratio)))
        bm = core.bottom(t, y, P, low, high, prod)["margin"]
        tm = core.top(t, y, prod, low, high)["margin"]
        min_bottom, min_top = min(min_bottom, bm), min(min_top, tm)
        blocks += 1
        if bm <= 0 or tm <= 0:
            return dict(passed=False, blocks=blocks, min_bottom=min_bottom,
                        min_top=min_top, reason="nonpositive finite-block margin")
        low = high + 1
    return dict(passed=True, blocks=blocks, min_bottom=min_bottom,
                min_top=min_top, reason="all floating-point finite blocks pass")


def initialize_worker(pairs, P, block_ratio, full_check, max_full_M1, max_blocks):
    global _WORKER_OPTIONS
    _WORKER_OPTIONS = dict(pairs=pairs, P=P, block_ratio=block_ratio,
                           full_check=full_check, max_full_M1=max_full_M1,
                           max_blocks=max_blocks)


def screen_one(xrow: dict[str, str]) -> dict[str, object]:
    """Screen one (m,d) row; safe to run in an independent worker process."""
    m, d = int(xrow["m"]), int(xrow["d"])
    xstar = float(xrow["X_star_candidate"])
    P = int(_WORKER_OPTIONS["P"])
    block_ratio = float(_WORKER_OPTIONS["block_ratio"])
    pairs = _WORKER_OPTIONS["pairs"]
    K = math.floor(math.sqrt(m * xstar / (4 * math.pi)))
    high = max(K, math.floor(K * block_ratio))
    divisor_scale = math.prod(p for p in core.primes_at_most(P) if m % p)
    core.configure(m, d, xstar, max_sum=250000,
                   max_character_index=divisor_scale * high)
    chosen = None
    for t0, y0 in pairs:
        lam = t0 + y0 * y0 / 2
        prod = core.product(t0, y0, P)
        try:
            top = core.top(t0, y0, prod, K, high)
            if top["margin"] <= 0:
                continue
            bottom = core.bottom(t0, y0, P, K, high, prod)
            if bottom["margin"] <= 0:
                continue
            tail = core.choose_tail(t0, y0, prod, margin_target=0.0)
            if tail is None or not tail["monotone"] or tail["margin"] <= 0:
                continue
        except (ArithmeticError, OverflowError, ValueError, ZeroDivisionError):
            continue
        chosen = {
            "m": m, "d": d, "parity_a": 0 if d > 0 else 1,
            "X_candidate": xstar, "P_cutoff": P,
            "t0": t0, "y0": y0, "lambda_L": lam,
            "initial_b_block_M": f"{K}:{high}",
            "initial_b_bottom_margin_float": bottom["margin"],
            "initial_b_top_margin_float": top["margin"],
            "c_tail_M1_candidate": tail["M1"],
            "c_tail_X1_candidate": tail["X1"],
            "c_tail_margin_float": tail["margin"],
            "full_b_status": "not checked", "region_a_status": "not checked",
            "overall_status": "candidate: initial region-(b) block and region-(c) tail pass floating-point screens only",
        }
        if _WORKER_OPTIONS["full_check"]:
            if int(tail["M1"]) <= int(_WORKER_OPTIONS["max_full_M1"]):
                # The full finite-block pass indexes coefficients through
                # D*M1, so enlarge the character table beyond the initial
                # block used in the inexpensive first-stage screen.
                core.configure(m, d, xstar, max_sum=250000,
                               max_character_index=divisor_scale * int(tail["M1"]))
                allb = full_b_screen(t0, y0, P, prod, K, int(tail["M1"]),
                                     block_ratio, int(_WORKER_OPTIONS["max_blocks"]))
                chosen["full_b_status"] = allb["reason"]
                chosen["full_b_blocks_checked"] = allb["blocks"]
                chosen["full_b_min_bottom_margin_float"] = allb["min_bottom"]
                chosen["full_b_min_top_margin_float"] = allb["min_top"]
            else:
                chosen["full_b_status"] = "not checked: M1 exceeds --max-full-M1"
        break
    if chosen is None:
        chosen = {
            "m": m, "d": d, "parity_a": 0 if d > 0 else 1,
            "X_candidate": xstar, "P_cutoff": P,
            "t0": "", "y0": "", "lambda_L": "",
            "initial_b_block_M": "", "initial_b_bottom_margin_float": "",
            "initial_b_top_margin_float": "", "c_tail_M1_candidate": "",
            "c_tail_X1_candidate": "", "c_tail_margin_float": "",
            "full_b_status": "not reached", "region_a_status": "not checked",
            "overall_status": "no pair in the supplied menu passed the initial b-block and c-tail screens",
        }
    return chosen


def write_screen_summary(results: list[dict[str, object]], min_m: int,
                         max_m: int, output: Path,
                         pairs: list[tuple[float, float]]) -> dict[str, object]:
    survivors = [row for row in results if row["t0"] != ""]
    largest_m = max((int(row["m"]) for row in survivors), default=None)
    summary = {
        "conductors": [min_m, max_m],
        "characters_screened": len(results),
        "surviving_initial_b_c_screens": len(survivors),
        "largest_surviving_conductor": largest_m,
        "largest_survivors": [row for row in survivors
                              if int(row["m"]) == largest_m] if largest_m is not None else [],
        "parameter_menu": pairs,
        "region_a": "not checked by this screen",
        "arithmetic": "ordinary floating point; screening only",
        "output_csv": str(output),
    }
    summary_path = output.with_name(output.stem + "_summary.json")
    summary_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--x-csv", type=Path, default=DEFAULT_X)
    parser.add_argument("--max-m", type=int, default=400000)
    parser.add_argument("--min-m", type=int, default=3)
    parser.add_argument("--P", type=int, default=5,
                        help="primes <=P in the region-(b) Euler product")
    parser.add_argument("--block-ratio", type=float, default=1.08)
    parser.add_argument("--full-check", action="store_true",
                        help="check all finite b-blocks for each selected candidate")
    parser.add_argument("--max-full-M1", type=int, default=1000000)
    parser.add_argument("--max-blocks", type=int, default=10000)
    parser.add_argument("--pairs-json", type=Path,
                        help="optional JSON list [[t0,y0], ...] overriding the default menu")
    parser.add_argument("--output", type=Path,
                        default=HERE / "output" / "lambda_candidates_all.csv")
    parser.add_argument("--progress-every", type=int, default=1000)
    parser.add_argument("--workers", type=int, default=min(8, os.cpu_count() or 1),
                        help="independent character processes (default: up to 8)")
    parser.add_argument("--summary-only", action="store_true",
                        help="rebuild the JSON summary from an existing complete output CSV")
    args = parser.parse_args()
    if args.summary_only:
        if not args.output.exists():
            parser.error(f"missing {args.output}")
        with args.output.open(newline="", encoding="utf-8") as stream:
            results = list(csv.DictReader(stream))
        summary = write_screen_summary(results, args.min_m, args.max_m, args.output,
                                       candidate_pairs(args.pairs_json))
        print(json.dumps(summary, indent=2))
        return
    if not args.x_csv.exists():
        parser.error(f"missing {args.x_csv}; run 01_select_all_X.py first")
    if args.P < 2 or args.block_ratio <= 1 or args.max_full_M1 < 1 or args.max_blocks < 1:
        parser.error("invalid P, block ratio, or scan limit")

    pairs = candidate_pairs(args.pairs_json)
    with args.x_csv.open(newline="", encoding="utf-8") as stream:
        x_rows = [row for row in csv.DictReader(stream)
                  if args.min_m <= int(row["m"]) <= args.max_m]
    if args.workers < 1:
        parser.error("--workers must be positive")
    results = []
    with ProcessPoolExecutor(
        max_workers=args.workers,
        initializer=initialize_worker,
        initargs=(pairs, args.P, args.block_ratio, args.full_check,
                  args.max_full_M1, args.max_blocks),
    ) as pool:
        for idx, result in enumerate(pool.map(screen_one, x_rows, chunksize=32), 1):
            results.append(result)
            if args.progress_every and idx % args.progress_every == 0:
                print(f"screened {idx}/{len(x_rows)} character rows; latest m={result['m']}, d={result['d']}", flush=True)

    args.output.parent.mkdir(parents=True, exist_ok=True)
    fields = list(results[0]) if results else ["m", "d"]
    with args.output.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields)
        writer.writeheader()
        writer.writerows(results)
    summary = write_screen_summary(results, args.min_m, args.max_m, args.output, pairs)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
