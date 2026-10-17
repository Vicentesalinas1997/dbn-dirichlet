#!/usr/bin/env python3
"""Collapse the per-character screens to the best row for each conductor."""

from __future__ import annotations

import argparse
import csv
import json
import math
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=HERE / "output" / "lambda_candidates_all.csv")
    parser.add_argument("--output", type=Path, default=HERE / "output" / "lambda_candidates_by_conductor.csv")
    args = parser.parse_args()
    if not args.input.exists():
        parser.error(f"missing {args.input}; run 02_screen_parameters_all.py first")
    grouped: dict[int, list[dict[str, str]]] = defaultdict(list)
    with args.input.open(newline="", encoding="utf-8") as stream:
        for row in csv.DictReader(stream):
            grouped[int(row["m"])].append(row)

    output_rows = []
    for m, rows in sorted(grouped.items()):
        passing = [row for row in rows if row.get("lambda_L", "")]
        best = min(passing, key=lambda row: float(row["lambda_L"])) if passing else None
        if best is None:
            output_rows.append({
                "m": m, "primitive_real_characters": len(rows),
                "characters_passing_initial_b_c_screen": 0,
                "best_d": "", "X_candidate": "", "t0": "", "y0": "",
                "lambda_L": "", "c_tail_M1_candidate": "",
                "M_min_region_a_diagnostic": "", "M_max_region_a_diagnostic": "",
                "region_a_fixed_M_diagnostic": "",
                "status": "no supplied pair passed the initial floating-point b/c screens",
            })
        else:
            x = float(best["X_candidate"])
            t = float(best["t0"])
            m_min = math.floor(math.sqrt(m * x / (4 * math.pi)))
            m_max = math.floor(math.sqrt(m * (x + 1 + math.pi * t / 4) / (4 * math.pi)))
            output_rows.append({
                "m": m, "primitive_real_characters": len(rows),
                "characters_passing_initial_b_c_screen": len(passing),
                "best_d": best["d"], "X_candidate": best["X_candidate"],
                "t0": best["t0"], "y0": best["y0"],
                "lambda_L": best["lambda_L"],
                "c_tail_M1_candidate": best["c_tail_M1_candidate"],
                "M_min_region_a_diagnostic": m_min,
                "M_max_region_a_diagnostic": m_max,
                "region_a_fixed_M_diagnostic": m_min == m_max,
                "status": "best menu candidate; floating-point initial b/c screen only",
            })
    args.output.parent.mkdir(parents=True, exist_ok=True)
    fields = list(output_rows[0])
    with args.output.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields)
        writer.writeheader()
        writer.writerows(output_rows)
    survivors = [row for row in output_rows if row["lambda_L"]]
    fixed_m = [row for row in survivors if row["region_a_fixed_M_diagnostic"] is True]
    summary = {
        "conductors_with_primitive_real_characters": len(output_rows),
        "conductors_with_at_least_one_initial_b_c_screen_candidate": len(survivors),
        "largest_conductor_with_candidate": max((int(row["m"]) for row in survivors), default=None),
        "candidates_with_fixed_M_region_a_diagnostic": len(fixed_m),
        "candidates_requiring_region_a_M_split": len(survivors) - len(fixed_m),
        "output_csv": str(args.output),
        "status": "candidate screen only; does not certify all zero-free regions",
    }
    summary_path = args.output.with_name(args.output.stem + "_summary.json")
    summary_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
