#!/usr/bin/env python3
"""Certify the six retuned characters and audit their D-strip inclusions.

The rigorous numerical checks are run on the enclosing D=1 domains.  Since
the regions for D=3/4 and D=5/6 are subsets of these domains, the same checks
cover all three strip bounds.  Region (a) is inherited from the saved larger
fixed-box Arb certificate; regions (b) and (c) are recomputed for the exact
retuned parameters.

Run from the Polymath folder with the Arb environment, for example:

    codigosfinales/.venv-arb/bin/python codigosfinales2/11_certify_retuned_D_cases.py
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import os
import subprocess
import sys
from fractions import Fraction
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OUTPUT = HERE / "output"
RUN_ROOT = OUTPUT / "retuned_D_certificates"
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


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def x_candidates() -> dict[tuple[int, int], str]:
    path = OUTPUT / "X_candidates_all.csv"
    with path.open(newline="", encoding="utf-8") as stream:
        return {(int(row["m"]), int(row["d"])): row["X_star_candidate"]
                for row in csv.DictReader(stream)}


def validate_parent_box(m: int, d: int, x: str, t: Fraction, y: Fraction) -> dict:
    tag = f"m{m}_d{d}"
    parent = OUTPUT / f"arb_certification_{tag}"
    report_path = parent / f"certificate_{tag}_all.json"
    box_csv = parent / "region_a_arb_certificate.csv"
    report = json.loads(report_path.read_text(encoding="utf-8"))
    if report.get("status") != "passed":
        raise ValueError(f"Parent region-(a) certificate is not passed: {report_path}")
    if report.get("region_a", {}).get("geometry_mode") != "fixed_box":
        raise ValueError(f"Parent certificate is not for a fixed enclosing box: {report_path}")
    if Fraction(str(report["X"])) != Fraction(x):
        raise ValueError(f"Parent certificate has a different X for (m,d)=({m},{d}).")
    if t > Fraction(str(report["t0"])) or y < Fraction(str(report["y0"])):
        raise ValueError(f"Retuned moving box is not contained in the saved parent box for {tag}.")
    if not report["region_a"].get("all_polygon_windings_isolate_zero"):
        raise ValueError(f"Parent winding certificate is incomplete for {tag}.")
    if not report["region_a"].get("all_endpoint_and_moving_time_margins_positive"):
        raise ValueError(f"Parent interval margins are not positive for {tag}.")
    return {
        "path": str(report_path), "sha256": sha256(report_path),
        "region_a_csv": str(box_csv), "region_a_csv_sha256": sha256(box_csv),
        "parent_t0": report["t0"], "parent_y0": report["y0"],
        "parent_min_interval_margin": report["region_a"]["minimum_moving_time_interval_margin_lower"],
        "parent_box": "[X,X+1] x [y_parent,1] x [0,t_parent]",
    }


def run_step(script: Path, config: Path, run_output: Path, *args: str) -> str:
    env = os.environ.copy()
    env["POLYMATH_CONFIG"] = str(config)
    env["POLYMATH_OUTPUT"] = str(run_output)
    completed = subprocess.run(
        [sys.executable, str(script), *args], cwd=ROOT, env=env,
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    log_dir = run_output / "logs"
    log_dir.mkdir(parents=True, exist_ok=True)
    log = log_dir / f"{script.stem}_{'_'.join(args) or 'full'}.log"
    log.write_text(completed.stdout, encoding="utf-8")
    if completed.returncode:
        raise RuntimeError(f"{script.name} failed; see {log}\n{completed.stdout[-2500:]}")
    print(completed.stdout, end="")
    return str(log)


def verify_case(case: tuple, x: str, force: bool) -> dict:
    m, d, t_text, y_text, m1, primes, nseg = case
    tag = f"m{m}_d{d}"
    t, y = Fraction(t_text), Fraction(y_text)
    lam = t + y * y / 2
    d_checks = {}
    for d_bound in D_VALUES:
        gap = d_bound * d_bound - y * y - 2 * t
        if gap <= 0:
            raise ValueError(f"(m,d)=({m},{d}) is not admissible for D={d_bound}.")
        d_checks[str(d_bound)] = {"gap_D_squared_minus_y0_squared_minus_2t0": str(gap)}

    parent = validate_parent_box(m, d, x, t, y)
    config = {
        "m": str(m), "d": str(d), "X": x,
        "t0": DECIMAL[t_text], "y0": DECIMAL[y_text], "M1": m1,
        "Euler_primes": list(primes),
        "D_values_covered": [str(dv) for dv in D_VALUES],
        "D_certificate_strategy": "D=1 enclosing domains contain the D=3/4 and D=5/6 domains",
    }
    case_root = RUN_ROOT / f"arb_{tag}"
    cfg_path = RUN_ROOT / f"config_{tag}.json"
    cfg_path.parent.mkdir(parents=True, exist_ok=True)
    cfg_path.write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
    report_dir = case_root / f"arb_certification_{tag}"
    full_left = report_dir / f"left_edge_full_{tag}.json"
    bc_report = report_dir / f"regions_bc_certificate_{tag}.json"
    must_run = force or not (full_left.exists() and bc_report.exists())
    if must_run:
        log_left = run_step(HERE / "04_certify_region_a.py", cfg_path, case_root,
                            "--full-left-only", "--left-segments", str(nseg))
        log_bc = run_step(HERE / "05_certify_regions_bc.py", cfg_path, case_root)
    else:
        log_left = str(case_root / "logs" / f"04_certify_region_a_full-left-only_--left-segments_{nseg}.log")
        log_bc = str(case_root / "logs" / "05_certify_regions_bc_full.log")

    left = json.loads(full_left.read_text(encoding="utf-8"))
    bc = json.loads(bc_report.read_text(encoding="utf-8"))
    if left.get("status") != "passed" or bc.get("status") != "passed":
        raise ValueError(f"Arb check did not pass for {tag}.")
    for report in (left, bc):
        for key, expected in (("m", m), ("d", d), ("X", x),
                              ("t0", DECIMAL[t_text]), ("y0", DECIMAL[y_text])):
            if str(report.get(key)) != str(expected):
                raise ValueError(f"Fresh Arb report parameter mismatch for {tag}: {key}.")

    case_summary = {
        "status": "passed on the D=1 enclosing domains; covers all listed D values",
        "m": m, "d": d, "X": x,
        "t0_exact": t_text, "y0_exact": y_text,
        "lambda_exact": str(lam), "lambda_decimal": float(lam),
        "D_admissibility": d_checks,
        "Euler_primes": list(primes), "M1": m1,
        "region_a_inherited_parent_certificate": parent,
        "fresh_full_left_edge_Arb_report": str(full_left),
        "fresh_regions_bc_Arb_report": str(bc_report),
        "logs": {"left_edge": log_left, "regions_bc": log_bc},
        "left_edge": left["left_edge"],
        "region_b": bc["region_b"],
        "region_c": bc["region_c"],
    }
    (case_root / f"combined_D_certificate_{tag}.json").write_text(
        json.dumps(case_summary, indent=2) + "\n", encoding="utf-8"
    )
    print(f"\nPASS {tag}: lambda={lam}; D in {{{', '.join(map(str, D_VALUES))}}}")
    return case_summary


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", help="run one case as m,d, for example 3,-3")
    parser.add_argument("--force", action="store_true", help="recompute even if fresh reports exist")
    args = parser.parse_args()
    xs = x_candidates()
    selected = CASES
    if args.case:
        m_text, d_text = args.case.split(",", 1)
        wanted = (int(m_text), int(d_text))
        selected = tuple(case for case in CASES if case[:2] == wanted)
        if not selected:
            raise SystemExit(f"No configured case {wanted}.")

    summaries = []
    for case in selected:
        m, d = case[:2]
        summaries.append(verify_case(case, xs[(m, d)], args.force))
    summary_path = RUN_ROOT / "retuned_D_certificate_summary.json"
    previous = {}
    if summary_path.exists():
        previous = {f"{r['m']},{r['d']}": r for r in json.loads(summary_path.read_text()).get("cases", [])}
    for row in summaries:
        previous[f"{row['m']},{row['d']}"] = row
    summary_path.write_text(json.dumps({
        "D_values": [str(d) for d in D_VALUES],
        "coverage_argument": "All numerical checks use D=1 domains, which contain the corresponding D=3/4 and D=5/6 domains.",
        "cases": list(previous.values()),
    }, indent=2) + "\n", encoding="utf-8")
    print(f"Summary: {summary_path}")


if __name__ == "__main__":
    main()
