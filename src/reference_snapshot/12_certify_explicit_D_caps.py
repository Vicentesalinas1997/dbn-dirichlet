#!/usr/bin/env python3
"""Recompute Arb region-(b)/(c) certificates on the three explicit D-strips.

Region (a) is covered by the already checked D=1 enclosing certificate. This
driver recomputes the D-dependent left edge, error envelopes, top edge, and
far-right tail for D=3/4, 5/6, and 1. Outputs are kept separate by D and case.

Run from the Polymath directory with the Arb Python environment:

    codigosfinales/.venv-arb/bin/python codigosfinales2/12_certify_explicit_D_caps.py
"""

from __future__ import annotations

import argparse
import csv
import hashlib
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
    (3, -3, "5311/20000", "49/400", 408437, (2, 5), 909),
    (4, -4, "5131/20000", "233/2000", 530969, (3, 5), 1043),
    (5, 5, "1351/5000", "267/2000", 241678, (2, 3, 7), 804),
    (7, -7, "1079/4000", "3/20", 185906, (2, 3, 5, 11, 13, 17), 722),
    (8, -8, "5111/20000", "251/2000", 530969, (3, 5), 993),
    (8, 8, "5111/20000", "251/2000", 530969, (3, 5), 993),
)
DECIMAL = {
    "5311/20000": "0.26555", "49/400": "0.1225",
    "5131/20000": "0.25655", "233/2000": "0.1165",
    "1351/5000": "0.2702", "267/2000": "0.1335",
    "1079/4000": "0.26975", "3/20": "0.15",
    "5111/20000": "0.25555", "251/2000": "0.1255",
}


def x_candidates() -> dict[tuple[int, int], str]:
    path = OUTPUT / "X_candidates_all.csv"
    with path.open(newline="", encoding="utf-8") as stream:
        return {(int(row["m"]), int(row["d"])): row["X_star_candidate"]
                for row in csv.DictReader(stream)}


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def validate_parent_box(m: int, d: int, x: str, t: Fraction,
                        y: Fraction) -> dict[str, object]:
    tag = f"m{m}_d{d}"
    path = OUTPUT / f"arb_certification_{tag}" / f"certificate_{tag}_all.json"
    report = json.loads(path.read_text(encoding="utf-8"))
    if (report.get("status") != "passed"
            or report.get("region_a", {}).get("geometry_mode") != "fixed_box"
            or Fraction(str(report["X"])) != Fraction(x)
            or t > Fraction(str(report["t0"]))
            or y < Fraction(str(report["y0"]))
            or report["region_a"].get("all_polygon_windings_isolate_zero") is not True
            or report["region_a"].get("all_endpoint_and_moving_time_margins_positive") is not True):
        raise ValueError(f"The saved enclosing region-(a) certificate does not cover {tag}.")
    return {
        "path": str(path), "sha256": sha256(path),
        "parent_t0": report["t0"], "parent_y0": report["y0"],
        "parent_min_interval_margin": report["region_a"]["minimum_moving_time_interval_margin_lower"],
        "parent_box": "[X,X+1] x [y_parent,1] x [0,t_parent]",
        "coverage": "The D-strip moving region (a) is a subset of this D=1 box.",
    }


def run_step(script: Path, config: Path, run_output: Path,
             *args: str) -> str:
    env = os.environ.copy()
    env["POLYMATH_CONFIG"] = str(config)
    env["POLYMATH_OUTPUT"] = str(run_output)
    completed = subprocess.run(
        [sys.executable, str(script), *args], cwd=ROOT, env=env,
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    log_dir = run_output / "logs"
    log_dir.mkdir(parents=True, exist_ok=True)
    suffix = "_".join(args) or "full"
    log = log_dir / f"{script.stem}_{suffix}.log"
    log.write_text(completed.stdout, encoding="utf-8")
    if completed.returncode:
        raise RuntimeError(f"{script.name} failed; see {log}\n{completed.stdout[-3000:]}")
    print(completed.stdout, end="")
    return str(log)


def run_pair(case: tuple, x: str, dcap: Fraction, force: bool) -> dict[str, object]:
    m, d, t_text, y_text, m1, primes, nseg = case
    t, y = Fraction(t_text), Fraction(y_text)
    gap = dcap**2 - y**2 - 2 * t
    if gap <= 0:
        raise ValueError(f"(m,d)=({m},{d}) is not admissible for D={dcap}.")
    tag = f"m{m}_d{d}"
    dtag = str(dcap).replace("/", "_")
    output = RUN_ROOT / f"D_{dtag}" / tag
    config_path = output / "config.json"
    config_path.parent.mkdir(parents=True, exist_ok=True)
    config = {
        "m": str(m), "d": str(d), "X": x,
        "t0": DECIMAL[t_text], "y0": DECIMAL[y_text], "M1": m1,
        "Euler_primes": list(primes), "D_cap": str(dcap),
        "D1_bottom_certificate": str(
            OUTPUT / "retuned_D_certificates" / f"arb_{tag}" / f"arb_certification_{tag}"
            / f"regions_bc_certificate_{tag}.json"
        ),
    }
    config_path.write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
    cert_dir = output / f"arb_certification_{tag}"
    left_path = cert_dir / f"left_edge_full_{tag}.json"
    bc_path = cert_dir / f"regions_bc_certificate_{tag}.json"
    logs: dict[str, str] = {}
    if force or not left_path.exists():
        logs["left_edge"] = run_step(
            HERE / "04_certify_region_a.py", config_path, output,
            "--full-left-only", "--left-segments", str(nseg),
        )
    if force or not bc_path.exists():
        logs["regions_bc"] = run_step(
            HERE / "05_certify_regions_bc.py", config_path, output,
        )
    left = json.loads(left_path.read_text(encoding="utf-8"))
    bc = json.loads(bc_path.read_text(encoding="utf-8"))
    if left.get("status") != "passed" or bc.get("status") != "passed":
        raise ValueError(f"Arb certificate did not pass for {tag}, D={dcap}.")
    for report in (left, bc):
        for key, expected in (("m", m), ("d", d), ("X", x),
                              ("t0", DECIMAL[t_text]), ("y0", DECIMAL[y_text])):
            if str(report.get(key)) != str(expected):
                raise ValueError(f"Stale report parameter {key} for {tag}, D={dcap}.")
    edge = bc["region_b"]["left_edge_domain"]
    if Fraction(str(edge["y_max"])) != dcap:
        raise ValueError(f"Region-(b) report has the wrong upper ordinate for D={dcap}.")

    a = left["left_edge"]
    b = bc["region_b"]
    c = bc["region_c"]
    result = {
        "status": "passed for the explicit D-strip; region (a) inherited from its D=1 enclosing certificate",
        "m": m, "d": d, "D": str(dcap), "X": x,
        "t0_exact": t_text, "y0_exact": y_text,
        "lambda_exact": str(t + y * y / 2),
        "admissibility_gap_D2_minus_y02_minus_2t0": str(gap),
        "region_a_parent_certificate": validate_parent_box(m, d, x, t, y),
        "region_a_D_specific_error_envelopes": {
            "eAB_uniform_upper": a["eAB_uniform_upper"],
            "eC_uniform_upper": a["eC_uniform_upper"],
            "full_left_edge_mesh_points": a["points"],
            "interpolation_radius_upper": a["interpolation_radius_upper"],
            "left_edge_minimum_modulus_lower": a["L_a_lower_bound"],
            "left_edge_phase_upper_radians": a["psi_a_upper_bound_radians"],
        },
        "region_b": {
            "blocks": b["blocks_certified"],
            "maximum_finite_eAB_upper": b["maximum_finite_block_eAB_upper"],
            "maximum_finite_eC_upper": b["maximum_finite_block_eC_upper"],
            "minimum_left_clearance_lower": b["left_edge_clearance_lower"],
            "minimum_right_clearance_lower": b["right_edge_clearance_lower"],
            "minimum_top_clearance_lower": b["minimum_top_edge_clearance_lower"],
            "minimum_bottom_clearance_lower": b["minimum_bottom_edge_clearance_lower"],
        },
        "region_c": {
            key: c[key] for key in (
                "M1", "X1", "A_plus_B_upper", "Q_c_upper",
                "eAB_c_upper", "eC_c_upper", "E_c_upper",
                "claim_c_clearance_lower", "right_edge_sector_clearance_lower",
                "monotonicity_condition_1", "monotonicity_condition_2",
            )
        },
        "full_left_edge_report": str(left_path),
        "regions_bc_report": str(bc_path),
        "logs": logs,
    }
    combined_path = output / f"explicit_D_certificate_{tag}.json"
    combined_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"\nPASS {tag}, D={dcap}: lambda={result['lambda_exact']}; "
          f"min b-bottom={b['minimum_bottom_edge_clearance_lower']}; "
          f"c-clearance={c['claim_c_clearance_lower']}")
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", help="one case m,d, for example 7,-7")
    parser.add_argument("--D", dest="d_caps", action="append",
                        help="D value: 3/4, 5/6, or 1; repeat to select several")
    parser.add_argument("--force", action="store_true", help="recompute existing reports")
    args = parser.parse_args()
    chosen_cases = CASES
    if args.case:
        wanted = tuple(map(int, args.case.split(",", 1)))
        chosen_cases = tuple(case for case in CASES if case[:2] == wanted)
        if not chosen_cases:
            raise SystemExit(f"No configured case {wanted}.")
    chosen_d = tuple(Fraction(s) for s in args.d_caps) if args.d_caps else D_VALUES
    if any(value not in D_VALUES for value in chosen_d):
        raise SystemExit("Allowed D values are 3/4, 5/6, and 1.")
    xs = x_candidates()
    summaries = []
    for dcap in chosen_d:
        for case in chosen_cases:
            m, d = case[:2]
            summaries.append(run_pair(case, xs[(m, d)], dcap, args.force))
    summary_path = RUN_ROOT / "explicit_D_certificate_summary.json"
    summary_path.parent.mkdir(parents=True, exist_ok=True)
    summary_path.write_text(json.dumps({
        "D_values": [str(v) for v in chosen_d],
        "case_count": len(summaries),
        "region_a_method": "Use the previously checked D=1 enclosing fixed box; the D-strip region (a) is a subset.",
        "region_bc_method": "Fresh 256-bit Arb interval checks on y0<=y<=D, with D-specific endpoint and error bounds.",
        "cases": summaries,
    }, indent=2) + "\n", encoding="utf-8")
    print(f"\nSummary written to {summary_path}")


if __name__ == "__main__":
    main()
