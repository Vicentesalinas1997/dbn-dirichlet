#!/usr/bin/env python3
"""Complete full region-(a),(b),(c) certificates for the current D-specific pairs.

Previously passed D=1 Arb reports are reused only for the identical exact
(m,d,t0,y0) tuple; the D=1 domain contains each smaller-D domain. Remaining
distinct tuples are run at the largest D for which that pair was selected.
"""

from __future__ import annotations

import csv
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess
import sys


CODE = Path(__file__).resolve().parent
ROOT = CODE.parent
OUT = CODE / "output"
INPUT = OUT / "D_specific_heuristic_refinement_fine_v5_m3_199.csv"
RUN_ROOT = OUT / "current_best_certification_v5"
GP = Path("/Applications/PariGP.app/Contents/Resources/bin/gp")
ARB_PY = Path("/Users/vicentesalinas/Desktop/Polymath/codigosfinales/.venv-arb/bin/python")
VERIFY_DEPS = ROOT / "revision_riemann_siegel" / "verification_dependencies"
D_VALUES = ("3/4", "5/6", "1")


def load_rows() -> list[dict[str, str]]:
    with INPUT.open(newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


def parse_report(path: Path) -> tuple[str, str, str, str, str] | None:
    try:
        report = json.loads(path.read_text(encoding="utf-8"))
    except Exception:
        return None
    if not isinstance(report, dict) or report.get("status") != "passed":
        return None
    config: dict = {}
    config_path = path.parent.parent / "selected_candidate.json"
    if config_path.is_file():
        try:
            config = json.loads(config_path.read_text(encoding="utf-8"))
        except Exception:
            config = {}
    m = str(report.get("m") or config.get("m") or "")
    d = str(report.get("d") or config.get("d") or "")
    t = str(report.get("t0") or config.get("t0") or "")
    y = str(report.get("y0") or config.get("y0") or "")
    cap = str(report.get("D_cap") or config.get("D_cap") or config.get("D") or "")
    if not all((m, d, t, y, cap)):
        return None
    return m, d, str(Fraction(t)), str(Fraction(y)), cap


def prior_D1_certificates() -> dict[tuple[str, str, str, str], Path]:
    found: dict[tuple[str, str, str, str], Path] = {}
    for path in OUT.rglob("certificate_*_all.json"):
        record = parse_report(path)
        if record and record[4] == "1":
            found[record[:4]] = path
    return found


def write_csv(path: Path, rows: list[dict[str, str]]) -> None:
    if not rows:
        return
    with path.open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)


def run_logged(command: list[str], *, cwd: Path, env: dict[str, str], log: Path) -> int:
    log.parent.mkdir(parents=True, exist_ok=True)
    with log.open("w", encoding="utf-8") as stream:
        return subprocess.run(command, cwd=cwd, env=env, stdout=stream,
                              stderr=subprocess.STDOUT, text=True).returncode


def certify_one(number: int, total: int, row: dict[str, str], gp_template: str) -> dict:
    m, d = int(row["m"]), int(row["d"])
    tag = f"m{m}_d{d}"
    case_dir = RUN_ROOT / f"direct_D_{row['D'].replace('/', '-')}_{tag}"
    case_dir.mkdir(parents=True, exist_ok=True)
    config = case_dir / "selected_candidate.json"
    gp_config = case_dir / "selected_candidate.gp"
    case_gp = case_dir / "region_a.gp"
    print(f"[{number}/{total}] starting D={row['D']}, (m,d)=({m},{d}), "
          f"(t0,y0)=({row['t0']},{row['y0']})", flush=True)

    # The exporter consumes a one-row parameter table. Keep every screened
    # auxiliary value (notably P and M1) from the row chosen for this D.
    params = case_dir / "parameters.csv"
    write_csv(params, [row])
    rc = run_logged([
        ARB_PY, str(CODE / "03_export_gp_config.py"), "--m", str(m), "--d", str(d),
        "--D", row["D"], "--x-csv", str(OUT / "X_candidates_all.csv"),
        "--parameters-csv", str(params), "--gp-output", str(gp_config),
        "--json-output", str(config),
    ], cwd=ROOT, env=os.environ.copy(), log=case_dir / "export.log")
    if rc:
        return {"m": m, "d": d, "D": row["D"], "t0": row["t0"], "y0": row["y0"],
                "status": "export_failed", "exit_code": rc, "case_dir": str(case_dir)}

    output_root = str(case_dir).replace("\\", "/")
    old_root = 'CODE_OUTPUT_ROOT = "/Users/vicentesalinas/Desktop/Polymath/codigosfinales2/output";'
    if old_root not in gp_template:
        return {"m": m, "d": d, "D": row["D"], "status": "gp_template_root_not_found"}
    customized = gp_template.replace(old_root, f'CODE_OUTPUT_ROOT = "{output_root}";')
    customized = customized.replace("RUN_LEFT_EDGE_CHECK = 1;", "RUN_LEFT_EDGE_CHECK = 0;")
    case_gp.write_text(customized, encoding="utf-8")
    if not GP.is_file():
        return {"m": m, "d": d, "D": row["D"], "status": "pari_gp_not_found", "path": str(GP)}
    rc = run_logged([str(GP), "-q", str(case_gp)], cwd=ROOT,
                    env=os.environ.copy(), log=case_dir / "region_a_gp.log")
    gp_text = (case_dir / "region_a_gp.log").read_text(encoding="utf-8", errors="replace")
    if rc or "RESULT: every active M-stripe passed" not in gp_text:
        return {"m": m, "d": d, "D": row["D"], "t0": row["t0"], "y0": row["y0"],
                "status": "region_a_gp_failed", "exit_code": rc,
                "log": str(case_dir / "region_a_gp.log"), "case_dir": str(case_dir)}

    env = os.environ.copy()
    env["PYTHONPATH"] = str(VERIFY_DEPS)
    env["POLYMATH_CONFIG"] = str(config)
    env["POLYMATH_OUTPUT"] = str(case_dir)
    rc = run_logged([ARB_PY, str(CODE / "04_certify_region_a.py"), "--left-segments", "4000"],
                    cwd=ROOT, env=env, log=case_dir / "region_a_arb.log")
    cert_dir = case_dir / f"arb_certification_{tag}"
    region_a_path = cert_dir / f"certificate_{tag}.json"
    if rc or not region_a_path.is_file():
        return {"m": m, "d": d, "D": row["D"], "t0": row["t0"], "y0": row["y0"],
                "status": "region_a_arb_failed", "exit_code": rc,
                "log": str(case_dir / "region_a_arb.log"), "case_dir": str(case_dir)}
    region_a = json.loads(region_a_path.read_text(encoding="utf-8"))
    left = region_a.get("left_edge", {})
    if (region_a.get("status") != "passed"
            or not region_a.get("region_a", {}).get("all_endpoint_and_moving_time_margins_positive", False)
            or left.get("full_height_certified") is not True
            or left.get("zero_free_inequality_certified") is not True):
        return {"m": m, "d": d, "D": row["D"], "t0": row["t0"], "y0": row["y0"],
                "status": "region_a_arb_incomplete", "report": str(region_a_path),
                "case_dir": str(case_dir)}

    rc = run_logged([ARB_PY, str(CODE / "05_certify_regions_bc.py")], cwd=ROOT,
                    env=env, log=case_dir / "regions_bc_arb.log")
    bc_path = cert_dir / f"regions_bc_certificate_{tag}.json"
    all_path = cert_dir / f"certificate_{tag}_all.json"
    if rc or not bc_path.is_file() or not all_path.is_file():
        return {"m": m, "d": d, "D": row["D"], "t0": row["t0"], "y0": row["y0"],
                "status": "regions_bc_failed_or_incomplete", "exit_code": rc,
                "log": str(case_dir / "regions_bc_arb.log"), "case_dir": str(case_dir)}
    bc = json.loads(bc_path.read_text(encoding="utf-8"))
    combined = json.loads(all_path.read_text(encoding="utf-8"))
    if bc.get("status") != "passed" or combined.get("status") != "passed":
        return {"m": m, "d": d, "D": row["D"], "t0": row["t0"], "y0": row["y0"],
                "status": "combined_certificate_failed", "report": str(all_path),
                "case_dir": str(case_dir)}
    lam = Fraction(row["t0"]) + Fraction(row["y0"])**2 / 2
    print(f"[{number}/{total}] passed all regions: lambda={lam}", flush=True)
    return {
        "m": m, "d": d, "D": row["D"], "t0": row["t0"], "y0": row["y0"],
        "lambda": str(lam), "status": "passed_all_regions", "certificate": str(all_path),
        "region_a_margin": region_a["region_a"]["minimum_moving_time_interval_margin_lower"],
        "region_b_bottom_clearance": bc["region_b"]["minimum_bottom_edge_clearance_lower"],
        "region_c_clearance": bc["region_c"]["claim_c_clearance_lower"],
        "case_dir": str(case_dir),
    }


def main() -> int:
    if not INPUT.is_file() or not GP.is_file() or not ARB_PY.is_file() or not VERIFY_DEPS.is_dir():
        raise SystemExit("Missing candidate CSV, GP executable, Arb Python, or verification dependencies.")
    all_rows = load_rows()
    candidates = [r for r in all_rows if r.get("t0") and r.get("y0")]
    prior = prior_D1_certificates()
    by_tuple: dict[tuple[str, str, str, str], list[dict[str, str]]] = {}
    for row in candidates:
        key = (row["m"], row["d"], str(Fraction(row["t0"])), str(Fraction(row["y0"])))
        by_tuple.setdefault(key, []).append(row)
    needed = []
    for key, group in by_tuple.items():
        if key in prior:
            continue
        # Run the largest D for which this exact pair is a candidate.
        selected = max(group, key=lambda r: Fraction(r["D"]))
        needed.append(selected)
    needed.sort(key=lambda r: (int(r["m"]), int(r["d"]), Fraction(r["D"])))

    # Publish the reuse plan before launching long computations.
    RUN_ROOT.mkdir(parents=True, exist_ok=True)
    plan = {"source_candidates": str(INPUT), "D_values": list(D_VALUES),
            "existing_exact_D1_certificates": len(prior),
            "distinct_candidate_tuples": len(by_tuple),
            "new_full_certifications_required": len(needed),
            "new_cases": [{k: r[k] for k in ("D", "m", "d", "t0", "y0", "tail_M1") if k in r}
                          for r in needed], "status": "in progress", "cases": []}
    summary = RUN_ROOT / "current_best_certification_summary.json"
    summary.write_text(json.dumps(plan, indent=2) + "\n", encoding="utf-8")
    print(f"Exact previous D=1 full certificates: {len(prior)}; "
          f"unique current tuples: {len(by_tuple)}; new complete runs: {len(needed)}.", flush=True)

    gp_template = (CODE / "03_region_a.gp").read_text(encoding="utf-8")
    results: list[dict] = []
    with ThreadPoolExecutor(max_workers=2) as pool:
        futures = {pool.submit(certify_one, i, len(needed), row, gp_template): row
                   for i, row in enumerate(needed, 1)}
        for future in as_completed(futures):
            row = futures[future]
            try:
                result = future.result()
            except Exception as exc:
                result = {"m": int(row["m"]), "d": int(row["d"]), "D": row["D"],
                          "t0": row["t0"], "y0": row["y0"],
                          "status": "worker_exception", "error": repr(exc)}
            results.append(result)
            results.sort(key=lambda c: (int(c["m"]), int(c["d"])))
            plan["cases"] = results
            plan["completed"] = len(results)
            plan["passed"] = sum(c.get("status") == "passed_all_regions" for c in results)
            plan["failed_or_incomplete"] = len(results) - int(plan["passed"])
            summary.write_text(json.dumps(plan, indent=2) + "\n", encoding="utf-8")
            print(f"Progress: {len(results)}/{len(needed)} new tuples; "
                  f"{plan['passed']} passed, {plan['failed_or_incomplete']} failed/incomplete.", flush=True)

    plan["status"] = "completed" if len(results) == len(needed) else "incomplete"
    plan["cases"] = results
    summary.write_text(json.dumps(plan, indent=2) + "\n", encoding="utf-8")

    # Map each exact tuple to its D=1 certificate, or to its newly run
    # certificate. Then record which D-specific rows are covered by inclusion.
    full_by_tuple = dict(prior)
    for c in results:
        if c.get("status") == "passed_all_regions":
            full_by_tuple[(str(c["m"]), str(c["d"]), str(Fraction(c["t0"])),
                           str(Fraction(c["y0"])))]=Path(c["certificate"])
    table = []
    for row in all_rows:
        if not row.get("t0") or not row.get("y0"):
            table.append({"D": row["D"], "m": row["m"], "d": row["d"],
                          "t0": "", "y0": "", "lambda": "", "status": "no_screened_pair",
                          "certificate_scope": "", "certificate": ""})
            continue
        key = (row["m"], row["d"], str(Fraction(row["t0"])), str(Fraction(row["y0"])))
        dcap = Fraction(row["D"])
        lam = Fraction(row["t0"]) + Fraction(row["y0"])**2 / 2
        source = full_by_tuple.get(key)
        if source:
            cert_record = parse_report(source)
            source_cap = Fraction(cert_record[4]) if cert_record else Fraction(0)
            same_or_larger = source_cap >= dcap
            in_cap = (Fraction(row["y0"]) < dcap
                      and lam < dcap * dcap / 2
                      and Fraction(row["y0"])**2 + 2*Fraction(row["t0"]) < dcap*dcap)
            passed = same_or_larger and in_cap
            status = "passed_all_regions" if passed else "certificate_scope_or_cap_mismatch"
            scope = f"direct_D={source_cap}" if source_cap == dcap else f"inherited_from_D={source_cap}_by_domain_inclusion"
            cert_path = str(source)
        else:
            status, scope, cert_path = "not_certified", "", ""
        table.append({"D": row["D"], "m": row["m"], "d": row["d"], "t0": row["t0"],
                      "y0": row["y0"], "lambda": str(lam), "status": status,
                      "certificate_scope": scope, "certificate": cert_path})
    fields = list(table[0]) if table else []
    with (RUN_ROOT / "current_best_pairs_by_D_certification.csv").open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=fields)
        writer.writeheader()
        writer.writerows(table)
    counts = {}
    for D in D_VALUES:
        subset = [r for r in table if r["D"] == D]
        counts[D] = {"rows": len(subset),
                     "passed": sum(r["status"] == "passed_all_regions" for r in subset),
                     "no_screened_pair": sum(r["status"] == "no_screened_pair" for r in subset),
                     "not_certified": sum(r["status"] == "not_certified" for r in subset)}
    plan["coverage_by_D"] = counts
    summary.write_text(json.dumps(plan, indent=2) + "\n", encoding="utf-8")
    print("Certification coverage by D:", json.dumps(counts, sort_keys=True), flush=True)
    print(f"Final table: {RUN_ROOT / 'current_best_pairs_by_D_certification.csv'}", flush=True)
    return 0 if all(v["passed"] + v["no_screened_pair"] == v["rows"] for v in counts.values()) else 1


if __name__ == "__main__":
    raise SystemExit(main())
