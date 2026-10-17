#!/usr/bin/env python3
"""Recompute the full left edge of region (b) for each explicit D-strip.

The D=1 Arb certificates are reused as the comparison baseline. For D<1,
this script builds a shorter uniform mesh on y0<=y<=D and certifies it with
the independent E=50 Arb evaluator. The full D-specific zero-free regions
remain covered by the union of the existing enclosing D=1 certificates.
"""

from __future__ import annotations

import csv
import json
import os
import subprocess
import sys
from fractions import Fraction
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OUTPUT = HERE / "output"
RUN_ROOT = OUTPUT / "explicit_D_certificates"
D_VALUES = (Fraction(3, 4), Fraction(5, 6), Fraction(1, 1))
CASES = (
    (3, -3), (4, -4), (5, 5), (7, -7), (8, -8), (8, 8),
)


def ceil_fraction(x: Fraction) -> int:
    return (x.numerator + x.denominator - 1) // x.denominator


def x_candidates() -> dict[tuple[int, int], str]:
    path = OUTPUT / "X_candidates_all.csv"
    with path.open(newline="", encoding="utf-8") as stream:
        return {(int(row["m"]), int(row["d"])): row["X_star_candidate"]
                for row in csv.DictReader(stream)}


def run_left_edge(config_path: Path, output: Path, nseg: int) -> str:
    env = os.environ.copy()
    env["POLYMATH_CONFIG"] = str(config_path)
    env["POLYMATH_OUTPUT"] = str(output)
    cmd = [sys.executable, str(HERE / "04_certify_region_a.py"),
           "--full-left-only", "--left-segments", str(nseg)]
    completed = subprocess.run(cmd, cwd=ROOT, env=env, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log_dir = output / "logs"
    log_dir.mkdir(parents=True, exist_ok=True)
    log = log_dir / f"left_edge_{config_path.parent.name}_N{nseg}.log"
    log.write_text(completed.stdout, encoding="utf-8")
    if completed.returncode:
        raise RuntimeError(f"Left-edge Arb check failed; see {log}\n{completed.stdout[-2000:]}")
    print(completed.stdout, end="")
    return str(log)


def main() -> None:
    xs = x_candidates()
    output_rows: list[dict[str, object]] = []
    for m, d in CASES:
        tag = f"m{m}_d{d}"
        baseline_dir = OUTPUT / "retuned_D_certificates" / f"arb_{tag}" / f"arb_certification_{tag}"
        baseline_path = baseline_dir / f"left_edge_full_{tag}.json"
        baseline = json.loads(baseline_path.read_text(encoding="utf-8"))
        e1 = baseline["left_edge"]
        y0 = Fraction(str(baseline["y0"]))
        n1 = int(e1["Nseg"])
        for dcap in D_VALUES:
            if dcap == 1:
                edge = e1
                report_path = baseline_path
                log_path = "existing D=1 Arb certificate"
                nseg = n1
            else:
                span_ratio = (dcap - y0) / (1 - y0)
                # The D=1 mesh used an extra segment beyond the .01 spacing
                # target. Scale that certified count to the shorter interval,
                # then retain one additional segment for rounding slack.
                nseg = ceil_fraction((n1 - 1) * span_ratio) + 1
                dtag = str(dcap).replace("/", "_")
                output = RUN_ROOT / f"D_{dtag}" / tag
                output.mkdir(parents=True, exist_ok=True)
                old_config = json.loads((OUTPUT / "retuned_D_certificates" / f"config_{tag}.json").read_text())
                config = dict(old_config)
                config["D_cap"] = str(dcap)
                config["D1_bottom_certificate"] = str(
                    OUTPUT / "retuned_D_certificates" / f"arb_{tag}" / f"arb_certification_{tag}"
                    / f"regions_bc_certificate_{tag}.json"
                )
                config_path = output / "config.json"
                config_path.write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
                log_path = run_left_edge(config_path, output, nseg)
                report_path = output / f"arb_certification_{tag}" / f"left_edge_full_{tag}.json"
                fresh = json.loads(report_path.read_text(encoding="utf-8"))
                if fresh.get("status") != "passed":
                    raise ValueError(f"Arb left-edge certificate did not pass for {tag}, D={dcap}.")
                edge = fresh["left_edge"]
            output_rows.append({
                "m": m, "d": d, "D": str(dcap), "X": xs[(m, d)],
                "t0": baseline["t0"], "y0": baseline["y0"],
                "Nseg": nseg,
                "interpolation_radius_upper": edge["interpolation_radius_upper"],
                "L_a_lower_bound": edge["L_a_lower_bound"],
                "psi_a_upper_bound_radians": edge["psi_a_upper_bound_radians"],
                "eAB_uniform_upper": edge["eAB_uniform_upper"],
                "eC_uniform_upper": edge["eC_uniform_upper"],
                "left_edge_minimum_margin_lower": edge["left_edge_minimum_margin_lower"],
                "certificate": str(report_path), "log": log_path,
            })
            print(f"PASS {tag}, D={dcap}: Nseg={nseg}, "
                  f"L_a={edge['L_a_lower_bound']}, "
                  f"margin={edge['left_edge_minimum_margin_lower']}")

    summary = RUN_ROOT / "D_left_edge_summary.json"
    summary.write_text(json.dumps({
        "status": "all listed full left edges passed Arb checks",
        "cases": output_rows,
        "D1_source": "existing full-height Arb certificates",
        "D_less_than_1_method": "fresh Arb/Acb mesh and D-specific error envelopes",
        "full_region_scope": "the D-specific domains are covered by the union of the already checked D=1 enclosing certificates",
    }, indent=2) + "\n", encoding="utf-8")
    csv_path = RUN_ROOT / "D_left_edge_summary.csv"
    with csv_path.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(output_rows[0]))
        writer.writeheader()
        writer.writerows(output_rows)
    print(f"Summary: {summary}")
    print(f"CSV: {csv_path}")


if __name__ == "__main__":
    main()
