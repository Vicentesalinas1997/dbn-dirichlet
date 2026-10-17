#!/usr/bin/env python3
"""Run GP and Arb all-region checks for the remaining m<=97 D=1 candidates.

The D=1 enclosing zero-free domains cover the corresponding D=5/6 and
D=3/4 domains. A passed case is written back to the long and wide CSVs only
when its exact lambda also satisfies the strict D-specific cutoff.
"""

from __future__ import annotations

import csv
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
import subprocess
import sys
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parent.parent
CODE_DIR = ROOT / "codigosfinales2"
OUT = CODE_DIR / "output"
SEARCH = OUT / "m3_97_search"
LONG_CSV = SEARCH / "pairs_m3_97_by_character_and_D.csv"
WIDE_CSV = SEARCH / "best_pairs_m3_97_wide.csv"
SUMMARY_JSON = SEARCH / "pairs_m3_97_by_character_and_D_summary.json"
P10_CSV = SEARCH / "P10_override_D_1.csv"
X_CSV = OUT / "X_candidates_all.csv"
BATCH_ROOT = OUT / "m3_97_full_certificates"
GP = Path("/Applications/PariGP.app/Contents/Resources/bin/gp")
PYTHON = Path("/Users/vicentesalinas/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/bin/python3.12")
PYTHONPATH = str(ROOT / "revision_riemann_siegel" / "verification_dependencies")


def write_rows(path: Path, rows: list[dict[str, str]]) -> None:
    with path.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def run(args: list[str], *, cwd: Path, env: dict[str, str], log: Path) -> int:
    log.parent.mkdir(parents=True, exist_ok=True)
    with log.open("w", encoding="utf-8") as stream:
        proc = subprocess.run(args, cwd=cwd, env=env, stdout=stream,
                              stderr=subprocess.STDOUT, text=True)
    return proc.returncode


def regenerate_summaries(rows: list[dict[str, str]]) -> None:
    # Compact wide table: one row per character, one pair/status set per D.
    by_char: dict[tuple[str, str], dict[str, dict[str, str]]] = {}
    for row in rows:
        by_char.setdefault((row["m"], row["d"]), {})[row["D"]] = row
    fields = ["m", "d", "parity_a"]
    for D, prefix in (("3/4", "d34"), ("5/6", "d56"), ("1", "d1")):
        fields += [f"{prefix}_t0", f"{prefix}_y0", f"{prefix}_lambda", f"{prefix}_status"]
    with WIDE_CSV.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields)
        writer.writeheader()
        for (m, d), by_D in sorted(by_char.items(), key=lambda item: (int(item[0][0]), int(item[0][1]))):
            first = by_D["3/4"]
            out = {"m": m, "d": d, "parity_a": first["parity_a"]}
            for D, prefix in (("3/4", "d34"), ("5/6", "d56"), ("1", "d1")):
                row = by_D[D]
                out[f"{prefix}_t0"] = row["recommended_t0"]
                out[f"{prefix}_y0"] = row["recommended_y0"]
                out[f"{prefix}_lambda"] = row["recommended_lambda"]
                out[f"{prefix}_status"] = row["recommended_status"] or row["screen_status"]
            writer.writerow(out)

    summary = json.loads(SUMMARY_JSON.read_text(encoding="utf-8"))
    complete: dict[str, list[dict[str, object]]] = {"3/4": [], "5/6": [], "1": []}
    for row in rows:
        if row["certificate_status"] != "fully certified":
            continue
        complete[row["D"]].append({
            "m": int(row["m"]), "d": int(row["d"]),
            "t0": row["certified_t0"], "y0": row["certified_y0"],
            "lambda": row["certified_lambda"],
            "certificate_source": row["certificate_source"],
        })
    summary["complete_certificates"] = complete
    SUMMARY_JSON.write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def main() -> int:
    BATCH_ROOT.mkdir(parents=True, exist_ok=True)
    rows = list(csv.DictReader(LONG_CSV.open(newline="", encoding="utf-8")))
    selected = [r for r in rows if r["D"] == "1" and r["screen_candidate_t0"]
                and r["certificate_status"] != "fully certified"]
    batch_summary_path = BATCH_ROOT / "batch_summary.json"
    batch_summary: dict[str, object] = {"status": "in progress", "candidates_total": len(selected), "workers": 3, "cases": []}
    cases: list[dict[str, object]] = []
    batch_summary["cases"] = cases
    batch_summary_path.write_text(json.dumps(batch_summary, indent=2) + "\n", encoding="utf-8")
    print(f"All-region D=1 certification queue: {len(selected)} character candidates.", flush=True)

    def certify_one(number: int, source_row: dict[str, str]) -> dict[str, object]:
        m, d = int(source_row["m"]), int(source_row["d"])
        case_dir = BATCH_ROOT / f"m{m}_d{d}"
        case_dir.mkdir(parents=True, exist_ok=True)
        config = case_dir / "selected_candidate.json"
        gp_config = case_dir / "selected_candidate.gp"
        exporter_log = case_dir / "export.log"
        gp_log = case_dir / "region_a_gp.log"
        regiona_log = case_dir / "region_a_arb.log"
        bc_log = case_dir / "regions_bc_arb.log"
        entry: dict[str, object] = {
            "m": m, "d": d, "D_tested": "1",
            "t0": source_row["screen_candidate_t0"],
            "y0": source_row["screen_candidate_y0"],
            "lambda": source_row["screen_lambda"],
            "status": "in progress", "case_dir": str(case_dir),
        }
        print(f"[{number}/{len(selected)}] (m,d)=({m},{d}), t0={entry['t0']}, y0={entry['y0']}: exporting", flush=True)

        export_cmd = [sys.executable, str(CODE_DIR / "03_export_gp_config.py"),
                      "--m", str(m), "--d", str(d), "--D", "1",
                      "--parameters-csv", str(P10_CSV), "--x-csv", str(X_CSV),
                      "--gp-output", str(gp_config), "--json-output", str(config)]
        export_rc = run(export_cmd, cwd=ROOT, env=os.environ.copy(), log=exporter_log)
        if export_rc:
            entry.update(status="export_failed", exit_code=export_rc)
            print(f"  export failed; see {exporter_log}", flush=True)
            return entry

        gp_text = (CODE_DIR / "03_region_a.gp").read_text(encoding="utf-8")
        gp_text = gp_text.replace(
            'CODE_OUTPUT_ROOT = "/Users/vicentesalinas/Desktop/Polymath/codigosfinales2/output";',
            f'CODE_OUTPUT_ROOT = "{case_dir}";')
        gp_text = gp_text.replace("RUN_LEFT_EDGE_CHECK = 1;", "RUN_LEFT_EDGE_CHECK = 0;")
        case_gp = case_dir / "region_a.gp"
        case_gp.write_text(gp_text, encoding="utf-8")
        print(f"  GP region-(a) contour running", flush=True)
        gp_rc = run([str(GP), "-q", str(case_gp)], cwd=ROOT,
                    env=os.environ.copy(), log=gp_log)
        gp_output = gp_log.read_text(encoding="utf-8", errors="replace")
        if gp_rc or "RESULT: every active M-stripe passed" not in gp_output:
            entry.update(status="region_a_gp_failed", exit_code=gp_rc,
                         gp_result=(gp_output.split("RESULT:")[-1].splitlines()[0].strip()
                                    if "RESULT:" in gp_output else "no final GP result"))
            print(f"  GP region-(a) did not pass; see {gp_log}", flush=True)
            return entry

        env = os.environ.copy()
        env["PYTHONPATH"] = PYTHONPATH
        env["POLYMATH_CONFIG"] = str(config)
        env["POLYMATH_OUTPUT"] = str(case_dir)
        print("  Arb region-(a) and independent full left-edge check running", flush=True)
        regiona_rc = run([str(PYTHON), str(CODE_DIR / "04_certify_region_a.py"),
                          "--left-segments", "4000"], cwd=ROOT, env=env, log=regiona_log)
        cert_dir = case_dir / f"arb_certification_m{m}_d{d}"
        regiona_report = cert_dir / f"certificate_m{m}_d{d}.json"
        if regiona_rc or not regiona_report.exists():
            entry.update(status="region_a_arb_failed", exit_code=regiona_rc,
                         report=str(regiona_report))
            print(f"  Arb region-(a) did not pass; see {regiona_log}", flush=True)
            return entry
        ar = json.loads(regiona_report.read_text(encoding="utf-8"))
        edge = ar.get("left_edge", {})
        if (ar.get("status") != "passed"
                or not ar.get("region_a", {}).get("all_endpoint_and_moving_time_margins_positive", False)
                or edge.get("full_height_certified") is not True
                or edge.get("zero_free_inequality_certified") is not True):
            entry.update(status="region_a_arb_failed", region_a_status=ar.get("status"),
                         report=str(regiona_report), left_edge=edge)
            print(f"  Arb region-(a) did not pass; see {regiona_log}", flush=True)
            return entry

        print("  Arb regions-(b)/(c) running", flush=True)
        bc_rc = run([str(PYTHON), str(CODE_DIR / "05_certify_regions_bc.py")],
                    cwd=ROOT, env=env, log=bc_log)
        bc_report = cert_dir / f"regions_bc_certificate_m{m}_d{d}.json"
        if bc_rc or not bc_report.exists():
            entry.update(status="regions_bc_failed_or_incomplete", exit_code=bc_rc,
                         report=str(bc_report))
            print(f"  Arb regions-(b)/(c) did not pass; see {bc_log}", flush=True)
            return entry
        br = json.loads(bc_report.read_text(encoding="utf-8"))
        all_report = cert_dir / f"certificate_m{m}_d{d}_all.json"
        if br.get("status") != "passed" or not all_report.exists():
            entry.update(status="regions_bc_failed", report=str(bc_report))
            print(f"  Arb regions-(b)/(c) did not pass; see {bc_log}", flush=True)
            return entry
        combined = json.loads(all_report.read_text(encoding="utf-8"))
        if combined.get("status") != "passed":
            entry.update(status="combined_certificate_incomplete", report=str(all_report))
            return entry

        # D=1 has now been fully checked. Apply the result to a smaller D only
        # when the exact parameter inequality is strict for that D.
        t, y = Fraction(source_row["screen_candidate_t0"]), Fraction(source_row["screen_candidate_y0"])
        lam = t + y * y / 2
        entry.update(status="passed_all_regions", region_a_min_margin=ar.get("region_a", {}).get("minimum_moving_time_interval_margin_lower"),
                     region_b_min_bottom_clearance=br.get("region_b", {}).get("minimum_bottom_edge_clearance_lower"),
                     region_c_clearance=br.get("region_c", {}).get("claim_c_clearance_lower"),
                     certificate=str(all_report), regions_bc_certificate=str(bc_report),
                     lambda_exact=str(lam))
        print(f"  passed all regions; exact lambda={lam}", flush=True)
        return entry

    # The per-character GP and Arb jobs use disjoint output directories. Run
    # three at once; only the main thread updates the shared CSV after a job
    # finishes, so the saved candidate table cannot be overwritten by stale
    # copies from concurrent workers.
    with ThreadPoolExecutor(max_workers=3) as pool:
        futures = {pool.submit(certify_one, i, row): (i, row)
                   for i, row in enumerate(selected, 1)}
        for future in as_completed(futures):
            number, source_row = futures[future]
            try:
                entry = future.result()
            except Exception as exc:  # keep the queue moving and record the failure
                entry = {"m": int(source_row["m"]), "d": int(source_row["d"]),
                         "D_tested": "1", "status": "worker_exception", "error": repr(exc)}
            cases.append(entry)
            if entry.get("status") == "passed_all_regions":
                m, d = int(source_row["m"]), int(source_row["d"])
                t = Fraction(source_row["screen_candidate_t0"])
                y = Fraction(source_row["screen_candidate_y0"])
                lam = t + y * y / 2
                all_report = str(entry["certificate"])
                for row in rows:
                    if row["m"] != str(m) or row["d"] != str(d):
                        continue
                    cap = Fraction(row["D"])
                    gap = cap * cap - y * y - 2 * t
                    if gap <= 0:
                        continue
                    row["certified_t0"] = str(t)
                    row["certified_y0"] = str(y)
                    row["certified_lambda"] = str(lam)
                    row["certified_admissibility_gap_D2_minus_y02_minus_2t0"] = str(gap)
                    row["certificate_scope"] = "full Arb D=1 regions (a)-(c); D-specific criterion and strict gap checked"
                    row["certificate_source"] = all_report
                    row["certificate_status"] = "fully certified"
                    row["recommended_t0"] = str(t)
                    row["recommended_y0"] = str(y)
                    row["recommended_lambda"] = str(lam)
                    row["recommended_status"] = "certified"
                write_rows(LONG_CSV, rows)
                regenerate_summaries(rows)
            batch_summary_path.write_text(json.dumps(batch_summary, indent=2) + "\n", encoding="utf-8")
            passed = sum(item.get("status") == "passed_all_regions" for item in cases)
            print(f"Completed {len(cases)}/{len(selected)}; {passed} fully certified so far.", flush=True)

    # Any GP or Arb failures remain explicitly listed; these are not turned
    # into certified rows. The CSV is still rewritten with all successful cases.
    write_rows(LONG_CSV, rows)
    regenerate_summaries(rows)
    batch_summary["status"] = "completed"
    batch_summary_path.write_text(json.dumps(batch_summary, indent=2) + "\n", encoding="utf-8")
    passed = sum(entry.get("status") == "passed_all_regions" for entry in cases)
    print(f"Batch complete: {passed}/{len(cases)} new characters passed all three regions.", flush=True)
    print(f"Summary: {batch_summary_path}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
