#!/usr/bin/env python3
"""Fully certify the stronger exploratory m=3 and m=4 candidates."""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
CODE = ROOT / "codigosfinales2"
OUT = CODE / "output"
SEARCH = OUT / "m3_97_search"
BATCH = OUT / "m3_m4_stronger_pair_audit"
PARAMETERS = SEARCH / "P10_override_D_1.csv"
X_CSV = OUT / "X_candidates_all.csv"
GP = Path("/Applications/PariGP.app/Contents/Resources/bin/gp")
PYTHON = Path("/Users/vicentesalinas/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/bin/python3.12")
PYTHONPATH = str(ROOT / "revision_riemann_siegel" / "verification_dependencies")
CASES = [(3, -3), (4, -4)]


def run(args: list[str], cwd: Path, env: dict[str, str], log: Path) -> int:
    log.parent.mkdir(parents=True, exist_ok=True)
    with log.open("w", encoding="utf-8") as stream:
        return subprocess.run(args, cwd=cwd, env=env, stdout=stream,
                              stderr=subprocess.STDOUT, text=True).returncode


def certify(case: tuple[int, int]) -> dict[str, object]:
    m, d = case
    case_dir = BATCH / f"m{m}_d{d}"
    case_dir.mkdir(parents=True, exist_ok=True)
    config = case_dir / "selected_candidate.json"
    gp_config = case_dir / "selected_candidate.gp"
    export_log = case_dir / "export.log"
    env = os.environ.copy()
    rc = run([
        sys.executable, str(CODE / "03_export_gp_config.py"),
        "--m", str(m), "--d", str(d), "--D", "1",
        "--parameters-csv", str(PARAMETERS), "--x-csv", str(X_CSV),
        "--gp-output", str(gp_config), "--json-output", str(config),
    ], ROOT, env, export_log)
    if rc:
        return {"m": m, "d": d, "status": "export_failed", "exit_code": rc}

    gp_source = (CODE / "03_region_a.gp").read_text(encoding="utf-8")
    gp_source = gp_source.replace(
        'CODE_OUTPUT_ROOT = "/Users/vicentesalinas/Desktop/Polymath/codigosfinales2/output";',
        f'CODE_OUTPUT_ROOT = "{case_dir}";')
    gp_source = gp_source.replace("RUN_LEFT_EDGE_CHECK = 1;", "RUN_LEFT_EDGE_CHECK = 0;")
    case_gp = case_dir / "region_a.gp"
    case_gp.write_text(gp_source, encoding="utf-8")
    gp_log = case_dir / "region_a_gp.log"
    rc = run([str(GP), "-q", str(case_gp)], ROOT, env, gp_log)
    gp_text = gp_log.read_text(encoding="utf-8", errors="replace")
    if rc or "RESULT: every active M-stripe passed" not in gp_text:
        return {"m": m, "d": d, "status": "region_a_gp_failed", "exit_code": rc}

    env["PYTHONPATH"] = PYTHONPATH
    env["POLYMATH_CONFIG"] = str(config)
    env["POLYMATH_OUTPUT"] = str(case_dir)
    regiona_log = case_dir / "region_a_arb.log"
    rc = run([str(PYTHON), str(CODE / "04_certify_region_a.py"),
              "--left-segments", "4000"], ROOT, env, regiona_log)
    cert_dir = case_dir / f"arb_certification_m{m}_d{d}"
    regiona_report = cert_dir / f"certificate_m{m}_d{d}.json"
    if rc or not regiona_report.is_file():
        return {"m": m, "d": d, "status": "region_a_arb_failed", "exit_code": rc}
    ar = json.loads(regiona_report.read_text(encoding="utf-8"))
    edge = ar.get("left_edge", {})
    if (ar.get("status") != "passed"
            or not ar.get("region_a", {}).get("all_endpoint_and_moving_time_margins_positive", False)
            or edge.get("full_height_certified") is not True
            or edge.get("zero_free_inequality_certified") is not True):
        return {"m": m, "d": d, "status": "region_a_arb_failed",
                "region_a_report": str(regiona_report)}

    bc_log = case_dir / "regions_bc_arb.log"
    rc = run([str(PYTHON), str(CODE / "05_certify_regions_bc.py")], ROOT, env, bc_log)
    bc_report = cert_dir / f"regions_bc_certificate_m{m}_d{d}.json"
    all_report = cert_dir / f"certificate_m{m}_d{d}_all.json"
    if rc or not bc_report.is_file() or not all_report.is_file():
        return {"m": m, "d": d, "status": "regions_bc_failed_or_incomplete", "exit_code": rc}
    br = json.loads(bc_report.read_text(encoding="utf-8"))
    combined = json.loads(all_report.read_text(encoding="utf-8"))
    if br.get("status") != "passed" or combined.get("status") != "passed":
        return {"m": m, "d": d, "status": "regions_bc_failed",
                "regions_bc_report": str(bc_report)}
    return {
        "m": m, "d": d, "status": "passed_all_regions",
        "t0": str(combined["t0"]), "y0": str(combined["y0"]),
        "certificate": str(all_report), "region_a_report": str(regiona_report),
        "regions_bc_report": str(bc_report),
        "region_a_min_margin": ar.get("region_a", {}).get("minimum_moving_time_interval_margin_lower"),
        "region_b_min_bottom_clearance": br.get("region_b", {}).get("minimum_bottom_edge_clearance_lower"),
        "region_c_clearance": br.get("region_c", {}).get("claim_c_clearance_lower"),
    }


def main() -> int:
    BATCH.mkdir(parents=True, exist_ok=True)
    results: list[dict[str, object]] = []
    with ThreadPoolExecutor(max_workers=2) as pool:
        futures = [pool.submit(certify, case) for case in CASES]
        for future in as_completed(futures):
            result = future.result()
            results.append(result)
            print(json.dumps(result, ensure_ascii=False), flush=True)
    summary = {"cases": sorted(results, key=lambda r: int(r["m"])),
               "status": "completed" if all(r.get("status") == "passed_all_regions" for r in results) else "review_required"}
    (BATCH / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"Summary: {BATCH / 'summary.json'}", flush=True)
    return 0 if summary["status"] == "completed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
