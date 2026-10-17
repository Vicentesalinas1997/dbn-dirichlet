#!/usr/bin/env python3
"""Run full PARI/GP and Arb certificates for screened characters 98<m<200.

The D=1 certificate is the largest zero-free domain. When its exact pair also
satisfies t0+y0^2/2 < D^2/2, the same certificate applies to that smaller D.
The input pairs are finite-search candidates; this driver verifies regions
(a), (b), and (c), but does not prove the parameter search was globally optimal.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import csv
from fractions import Fraction
import json
import os
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent.parent
CODE = Path(__file__).resolve().parent
OUT = CODE / "output"
GP = Path("/Applications/PariGP.app/Contents/Resources/bin/gp")
X_CSV = OUT / "X_candidates_all.csv"
PARAMETERS = OUT / "m98_199_local_refine_D_1.csv"
RUN_ROOT = OUT / "m98_199_full_certificates"
VERIFY_DEPS = ROOT / "revision_riemann_siegel" / "verification_dependencies"


def read_rows(path: Path) -> list[dict[str, str]]:
    with path.open(newline="", encoding="utf-8") as stream:
        return [dict(row) for row in csv.DictReader(stream)]


def run_logged(command: list[str], *, cwd: Path, env: dict[str, str], log: Path) -> int:
    log.parent.mkdir(parents=True, exist_ok=True)
    with log.open("w", encoding="utf-8") as stream:
        result = subprocess.run(command, cwd=cwd, env=env, stdout=stream,
                                stderr=subprocess.STDOUT, text=True)
    return result.returncode


def certify_one(number: int, total: int, row: dict[str, str],
                gp_template: str, left_segments: int) -> dict[str, object]:
    m, d = int(row["m"]), int(row["d"])
    case_dir = RUN_ROOT / f"m{m}_d{d}"
    case_dir.mkdir(parents=True, exist_ok=True)
    config = case_dir / "selected_candidate.json"
    gp_config = case_dir / "selected_candidate.gp"
    case_gp = case_dir / "region_a.gp"
    exporter_log = case_dir / "export.log"
    gp_log = case_dir / "region_a_gp.log"
    a_log = case_dir / "region_a_arb.log"
    bc_log = case_dir / "regions_bc_arb.log"
    print(f"[{number}/{total}] (m,d)=({m},{d}), pair=({row['t0']},{row['y0']}): starting", flush=True)

    export = [sys.executable, str(CODE / "03_export_gp_config.py"),
              "--m", str(m), "--d", str(d), "--D", "1",
              "--x-csv", str(X_CSV), "--parameters-csv", str(PARAMETERS),
              "--gp-output", str(gp_config), "--json-output", str(config)]
    rc = run_logged(export, cwd=ROOT, env=os.environ.copy(), log=exporter_log)
    if rc:
        return {"m": m, "d": d, "status": "export_failed", "exit_code": rc,
                "case_dir": str(case_dir)}

    output_root = str(case_dir).replace('\\', '/')
    customized = gp_template.replace(
        'CODE_OUTPUT_ROOT = "/Users/vicentesalinas/Desktop/Polymath/codigosfinales2/output";',
        f'CODE_OUTPUT_ROOT = "{output_root}";')
    customized = customized.replace("RUN_LEFT_EDGE_CHECK = 1;", "RUN_LEFT_EDGE_CHECK = 0;")
    case_gp.write_text(customized, encoding="utf-8")
    if str(case_dir) in gp_template:
        return {"m": m, "d": d, "status": "template_path_collision", "case_dir": str(case_dir)}

    if not GP.exists():
        return {"m": m, "d": d, "status": "pari_gp_not_found", "path": str(GP)}
    rc = run_logged([str(GP), "-q", str(case_gp)], cwd=ROOT,
                    env=os.environ.copy(), log=gp_log)
    gp_output = gp_log.read_text(encoding="utf-8", errors="replace")
    if rc or "RESULT: every active M-stripe passed" not in gp_output:
        return {"m": m, "d": d, "status": "region_a_gp_failed", "exit_code": rc,
                "log": str(gp_log), "case_dir": str(case_dir)}

    env = os.environ.copy()
    env["PYTHONPATH"] = str(VERIFY_DEPS)
    env["POLYMATH_CONFIG"] = str(config)
    env["POLYMATH_OUTPUT"] = str(case_dir)
    rc = run_logged([sys.executable, str(CODE / "04_certify_region_a.py"),
                     "--left-segments", str(left_segments)],
                    cwd=ROOT, env=env, log=a_log)
    cert_dir = case_dir / f"arb_certification_m{m}_d{d}"
    region_a = cert_dir / f"certificate_m{m}_d{d}.json"
    if rc or not region_a.exists():
        return {"m": m, "d": d, "status": "region_a_arb_failed", "exit_code": rc,
                "log": str(a_log), "report": str(region_a)}
    ar = json.loads(region_a.read_text(encoding="utf-8"))
    edge = ar.get("left_edge", {})
    if (ar.get("status") != "passed"
            or not ar.get("region_a", {}).get("all_endpoint_and_moving_time_margins_positive", False)
            or edge.get("full_height_certified") is not True
            or edge.get("zero_free_inequality_certified") is not True):
        return {"m": m, "d": d, "status": "region_a_arb_incomplete",
                "report": str(region_a), "log": str(a_log)}

    rc = run_logged([sys.executable, str(CODE / "05_certify_regions_bc.py")],
                    cwd=ROOT, env=env, log=bc_log)
    region_bc = cert_dir / f"regions_bc_certificate_m{m}_d{d}.json"
    all_report = cert_dir / f"certificate_m{m}_d{d}_all.json"
    if rc or not region_bc.exists() or not all_report.exists():
        return {"m": m, "d": d, "status": "regions_bc_failed_or_incomplete",
                "exit_code": rc, "log": str(bc_log), "report": str(region_bc)}
    br = json.loads(region_bc.read_text(encoding="utf-8"))
    combined = json.loads(all_report.read_text(encoding="utf-8"))
    if br.get("status") != "passed" or combined.get("status") != "passed":
        return {"m": m, "d": d, "status": "combined_certificate_failed",
                "report": str(all_report), "log": str(bc_log)}

    t, y = Fraction(row["t0"]), Fraction(row["y0"])
    lam = t + y * y / 2
    print(f"[{number}/{total}] (m,d)=({m},{d}) passed all regions; lambda={lam}", flush=True)
    return {
        "m": m, "d": d, "status": "passed_all_regions",
        "t0": str(t), "y0": str(y), "lambda": str(lam),
        "region_a_margin": ar["region_a"]["minimum_moving_time_interval_margin_lower"],
        "region_b_bottom_clearance": br["region_b"]["minimum_bottom_edge_clearance_lower"],
        "region_c_clearance": br["region_c"]["claim_c_clearance_lower"],
        "certificate": str(all_report), "case_dir": str(case_dir),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-m", type=int, default=99)
    parser.add_argument("--max-m", type=int, default=199)
    parser.add_argument("--workers", type=int, default=3)
    parser.add_argument("--left-segments", type=int, default=4000)
    args = parser.parse_args()
    if not (3 <= args.min_m <= args.max_m <= 400000):
        parser.error("require 3 <= min-m <= max-m <= 400000")
    if args.workers < 1 or args.left_segments < 1:
        parser.error("workers and left-segments must be positive")
    if not VERIFY_DEPS.exists():
        parser.error(f"missing verification dependencies: {VERIFY_DEPS}")

    RUN_ROOT.mkdir(parents=True, exist_ok=True)
    gp_template = (CODE / "03_region_a.gp").read_text(encoding="utf-8")
    selected = [r for r in read_rows(PARAMETERS)
                if r.get("D") == "1" and r.get("t0") and r.get("y0")
                and args.min_m <= int(r["m"]) <= args.max_m]
    selected.sort(key=lambda r: (int(r["m"]), int(r["d"])))
    summary_path = RUN_ROOT / "batch_summary.json"
    batch = {"status": "in progress", "conductors": [args.min_m, args.max_m],
             "D_certified": "1", "candidates": len(selected), "workers": args.workers,
             "left_segments": args.left_segments, "cases": []}
    summary_path.write_text(json.dumps(batch, indent=2) + "\n", encoding="utf-8")
    print(f"All-region D=1 certification queue: {len(selected)} characters.", flush=True)

    results: list[dict[str, object]] = []
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        futures = {pool.submit(certify_one, i, len(selected), row, gp_template,
                               args.left_segments): row
                   for i, row in enumerate(selected, 1)}
        for future in as_completed(futures):
            row = futures[future]
            try:
                result = future.result()
            except Exception as exc:
                result = {"m": int(row["m"]), "d": int(row["d"]),
                          "status": "worker_exception", "error": repr(exc)}
            results.append(result)
            results.sort(key=lambda r: (int(r["m"]), int(r["d"])))
            batch["cases"] = results
            batch["passed"] = sum(r.get("status") == "passed_all_regions" for r in results)
            batch["failed_or_incomplete"] = len(results) - int(batch["passed"])
            summary_path.write_text(json.dumps(batch, indent=2) + "\n", encoding="utf-8")
            print(f"Completed {len(results)}/{len(selected)}; "
                  f"{batch['passed']} passed all regions.", flush=True)

    passed = sum(r.get("status") == "passed_all_regions" for r in results)
    batch["status"] = "completed" if passed == len(selected) else "completed_with_failures"
    summary_path.write_text(json.dumps(batch, indent=2) + "\n", encoding="utf-8")
    print(f"Batch complete: {passed}/{len(selected)} full D=1 certificates passed.")
    print(f"Summary: {summary_path}")
    return 0 if passed == len(selected) else 1


if __name__ == "__main__":
    raise SystemExit(main())
