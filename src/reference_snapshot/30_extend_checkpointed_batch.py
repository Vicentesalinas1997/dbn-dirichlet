#!/usr/bin/env python3
"""Sequential, resumable search and Arb certification beyond the m<=200 table.

One subprocess runs at a time. Completed stages are checkpointed atomically;
each search or certificate attempt has a timeout. Existing numerical scripts
and input rows are copied into the run directory before the first attempt.
Nothing in previous certificate directories or the manuscript is modified.
"""

from __future__ import annotations

import argparse
import csv
import fcntl
from fractions import Fraction
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time
from datetime import datetime, timezone

CODE = Path(__file__).resolve().parent
ROOT = CODE.parent
OUT = CODE / "output"
GP = Path("/Applications/PariGP.app/Contents/Resources/bin/gp")
ARB_PY = ROOT / "codigosfinales" / ".venv-arb" / "bin" / "python"
VERIFY_DEPS = ROOT / "revision_riemann_siegel" / "verification_dependencies"
DS = ("1", "5/6", "3/4")
ACTIVE_PROCESS: subprocess.Popen | None = None
STATE: dict = {}
RUN: Path
OPTIONS: argparse.Namespace


def now() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def atomic_json(path: Path, value: object) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")
    temporary.replace(path)


def write_csv(path: Path, rows: list[dict]) -> None:
    fields = sorted({k for row in rows for k in row})
    temporary = path.with_suffix(path.suffix + ".tmp")
    with temporary.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields)
        writer.writeheader()
        writer.writerows(rows)
    temporary.replace(path)


def save_state() -> None:
    STATE["updated_at"] = now()
    STATE["completed_character_D_cases"] = len(STATE["results"])
    STATE["passed_character_D_cases"] = sum(r["status"].startswith("passed_") for r in STATE["results"])
    STATE["characters_completed"] = sum(
        all(any((r["m"], r["d"], r["D"]) == (m, d, D) for r in STATE["results"]) for D in DS)
        for m, d in STATE["characters"])
    atomic_json(RUN / "batch_state.json", STATE)
    if STATE["results"]:
        write_csv(RUN / "results_by_character_and_D.csv", STATE["results"])


def clean_env() -> dict[str, str]:
    env = {k: v for k, v in os.environ.items() if not k.startswith("POLYMATH_")}
    for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
        env[name] = "1"
    env["PYTHONUNBUFFERED"] = "1"
    return env


def stop_child() -> None:
    global ACTIVE_PROCESS
    process = ACTIVE_PROCESS
    if process is not None and process.poll() is None:
        try:
            os.killpg(process.pid, signal.SIGTERM)
            process.wait(timeout=5)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
        except ProcessLookupError:
            pass
    ACTIVE_PROCESS = None


def interrupted(signum, frame) -> None:
    stop_child()
    STATE["status"] = "interrupted; resume with the same command"
    STATE["active_child_pid"] = None
    if STATE:
        save_state()
    raise SystemExit(128 + signum)


def run_logged(command, *, cwd: Path, env: dict, log: Path) -> int:
    """Resume a completed stage, or execute it with a per-stage deadline."""
    global ACTIVE_PROCESS
    command = [str(v) for v in command]
    stage_path = log.with_name(log.stem + "_stage.json")
    fingerprint = hashlib.sha256(json.dumps(command).encode()).hexdigest()
    if stage_path.exists():
        old = json.loads(stage_path.read_text())
        if old.get("status") == "completed" and old.get("returncode") == 0 and old.get("command_hash") == fingerprint:
            print(f"  Reusing completed stage: {log.stem}", flush=True)
            return 0
    if log.stem == "search":
        timeout = OPTIONS.search_timeout
    elif log.stem == "region_a_gp":
        timeout = OPTIONS.gp_timeout
        # GP appends CSVs. Discard only this incomplete attempt's GP outputs
        # before restarting the stage, never earlier successful certificates.
        for folder in ("gp_region_a_full_boundary_time", "gp_region_a_left_edge"):
            directory = log.parent / folder
            if directory.exists():
                for path in directory.glob("*.csv"):
                    path.unlink()
    elif log.stem == "export":
        timeout = 60
    else:
        timeout = OPTIONS.arb_timeout
    stage = {"status": "running", "command": command, "command_hash": fingerprint,
             "started_at": now(), "timeout_seconds": timeout}
    started = time.monotonic()
    log.parent.mkdir(parents=True, exist_ok=True)
    print(f"  Starting {log.stem}; limit {timeout/60:g} minutes", flush=True)
    with log.open("w", encoding="utf-8") as stream:
        ACTIVE_PROCESS = subprocess.Popen(command, cwd=cwd, env=env, stdout=stream,
                                          stderr=subprocess.STDOUT, text=True, start_new_session=True)
        stage["pid"] = ACTIVE_PROCESS.pid
        atomic_json(stage_path, stage)
        STATE["active_stage"] = str(log)
        STATE["active_child_pid"] = ACTIVE_PROCESS.pid
        save_state()
        try:
            rc = ACTIVE_PROCESS.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            stop_child()
            rc = 124
            stage["status"] = "timed_out"
        else:
            ACTIVE_PROCESS = None
            stage["status"] = "completed" if rc == 0 else "failed"
    stage.update(returncode=rc, finished_at=now(), elapsed_seconds=time.monotonic()-started)
    atomic_json(stage_path, stage)
    STATE["active_child_pid"] = None
    save_state()
    return rc


def read_rows(path: Path) -> list[dict]:
    with path.open(newline="", encoding="utf-8") as stream:
        return list(csv.DictReader(stream))


def initialize_inputs() -> None:
    """Freeze the relevant sources, exact decimal X rows, and best old seeds."""
    from quadratic_characters import fundamental_discriminants
    manifest = RUN / "manifest.json"
    if manifest.exists():
        saved = json.loads(manifest.read_text())
        if saved["conductors"] != [OPTIONS.min_m, OPTIONS.max_m]:
            raise ValueError("The run directory belongs to a different conductor range.")
        for name, digest in saved["source_sha256"].items():
            if hashlib.sha256((RUN / "code" / name).read_bytes()).hexdigest() != digest:
                raise ValueError(f"Frozen source changed: {name}. Use a new run directory.")
        return
    expected = sorted((m, d) for m, d in fundamental_discriminants(OPTIONS.max_m) if m >= OPTIONS.min_m)
    keys = set(expected)
    xrows = [r for r in read_rows(OUT / "X_candidates_all.csv") if (int(r["m"]), int(r["d"])) in keys]
    if set((int(r["m"]), int(r["d"])) for r in xrows) != keys or len(xrows) != len(keys):
        raise ValueError("X input does not contain exactly one row per fundamental discriminant.")
    seed_rows = {}
    for filename in ("lambda_candidates_all.csv", "lambda_candidates_m20k_expanded.csv"):
        path = OUT / filename
        if not path.exists():
            continue
        for row in read_rows(path):
            key = int(row["m"]), int(row["d"])
            if key not in keys or not row.get("t0") or not row.get("y0"):
                continue
            t, y = Fraction(row["t0"]), Fraction(row["y0"])
            lam = t + y*y/2
            if key not in seed_rows or lam < Fraction(seed_rows[key]["lambda_L"]):
                seed_rows[key] = {"m": str(key[0]), "d": str(key[1]), "t0": str(t), "y0": str(y),
                                  "lambda_L": str(lam), "P": row.get("P_cutoff") or row.get("P") or "5",
                                  "source": str(path)}
    if keys - set(seed_rows):
        raise ValueError(f"Missing search seeds: {sorted(keys - set(seed_rows))}")
    (RUN / "code").mkdir(parents=True, exist_ok=True)
    sources = ("03_export_gp_config.py", "03_region_a.gp", "04_certify_region_a.py", "05_certify_regions_bc.py",
               "15_refine_best_pairs_by_D.py", "27_certify_current_best_pairs_v5.py", "quadratic_characters.py",
               "screening_core.py", "31_search_one_checkpointed.py", "30_extend_checkpointed_batch.py")
    hashes = {}
    for name in sources:
        content = (CODE / name).read_bytes()
        (RUN / "code" / name).write_bytes(content)
        hashes[name] = hashlib.sha256(content).hexdigest()
    write_csv(RUN / "X_input.csv", xrows)
    write_csv(RUN / "seed_input.csv", list(seed_rows.values()))
    atomic_json(manifest, {"created_at": now(), "conductors": [OPTIONS.min_m, OPTIONS.max_m],
                          "characters": expected, "D_values": list(DS), "source_sha256": hashes,
                          "search": {"coarse_steps": [0.005, 0.005], "fine_steps": [0.0025, 0.0025],
                                     "cutoffs": [5, 7], "max_tail_M1": OPTIONS.max_tail_M1,
                                     "max_full_b_trials": 24, "max_certificate_attempts_per_D": 3},
                          "arithmetic_scope": "Exploratory search followed by independent Arb checks of regions (a),(b),(c).",
                          "hypotheses": "For D<1 the Lambda bound additionally assumes the corresponding global initial zero strip; this computation does not prove that hypothesis."})


def audit_certificate(result: dict, row: dict) -> None:
    """Check parameter identity, D geometry, Platt height, all edges and margins."""
    from flint import arb, ctx
    ctx.prec = 256
    case = Path(result["case_dir"])
    config = json.loads((case / "selected_candidate.json").read_text())
    all_report = json.loads(Path(result["certificate"]).read_text())
    m, d = int(row["m"]), int(row["d"])
    tag = f"m{m}_d{d}"
    bc = json.loads((case / f"arb_certification_{tag}" / f"regions_bc_certificate_{tag}.json").read_text())
    for data in (config, all_report, bc):
        for key in ("m", "d", "t0", "y0"):
            if Fraction(str(data[key])) != Fraction(str(row[key])):
                raise ValueError(f"Certificate parameter mismatch: {key}")
        if Fraction(str(data["X"])) != Fraction(config["X"]):
            raise ValueError("Certificate X mismatch")
    D = Fraction(row["D"])
    if Fraction(config["D_cap"]) != D or config["geometry_mode"] != "moving_strip":
        raise ValueError("Certificate D/geometry mismatch")
    t, y = Fraction(row["t0"]), Fraction(row["y0"])
    lam = t+y*y/2
    if not (0 < t <= Fraction(1, 2) and y > 0 and lam < D*D/2):
        raise ValueError("Strict D-dependent admissibility failed")
    A = Fraction(15, 2) if d > 0 else Fraction(15, 4)
    height = max(Fraction(10**8, m), 200+A*Fraction(10**7, m))
    X = Fraction(config["X"])
    if not (m >= 3 and m <= 400000 and Fraction(480) <= X <= 2*height):
        raise ValueError("Initial Platt rectangle is not covered")
    a = all_report["region_a"]
    if (all_report["status"] != "passed" or bc["status"] != "passed"
            or a.get("all_polygon_windings_isolate_zero") is not True
            or a.get("all_endpoint_and_moving_time_margins_positive") is not True):
        raise ValueError("Incomplete winding/time certificate")
    edge = bc["region_b"]["left_edge_domain"]
    if any(Fraction(str(edge[k])) != expected for k, expected in
           (("x", X), ("t", t), ("y_min", y), ("y_max", D))):
        raise ValueError("Region (b) full-height left edge mismatch")
    if bc["region_b"].get("all_four_edges_certified") is not True:
        raise ValueError("Region (b) has an unverified edge")
    M1 = int(row["tail_M1"])
    if int(config["M1"]) != M1 or int(bc["M1"]) != M1:
        raise ValueError("Tail truncation mismatch")
    k = int(bc["region_b"]["M_range"][0])
    delta = (m*arb(config["X"])/(4*arb.pi())).sqrt()
    if not (bool(delta >= k) and bool(delta < k+1)) or bc["region_b"]["M_range"][1] != M1:
        raise ValueError("Region (b) M-range does not start at M(X,0)")
    delta_right = (m*(arb(config["X"])+(arb(str(D))**2-arb(str(y))**2).sqrt()
                        + arb.pi()*arb(str(t))/4)/(4*arb.pi())).sqrt()
    if bool(delta_right < k+1) and a["active_M_stripes"] != [k]:
        raise ValueError("Fixed-M barrier coverage does not match its exact Arb range")
    for key in ("monotonicity_condition_1", "monotonicity_condition_2"):
        if bc["region_c"].get(key) is not True:
            raise ValueError(f"Missing region (c) monotonicity: {key}")
    margins = [a["minimum_endpoint_margin_lower"], a["minimum_moving_time_interval_margin_lower"],
               bc["region_b"]["left_edge_clearance_lower"], bc["region_b"]["right_edge_clearance_lower"],
               bc["region_b"]["minimum_top_edge_clearance_lower"], bc["region_b"]["minimum_bottom_edge_clearance_lower"],
               bc["region_c"]["claim_c_clearance_lower"]]
    if not all(bool(arb(str(v)) > 0) for v in margins):
        raise ValueError("A certified margin is not strictly positive")
    audit = {"status": "passed", "audited_at": now(), "m": m, "d": d, "D": str(D),
             "X": str(X), "t0": str(t), "y0": str(y), "lambda": str(lam),
             "checks": ["exact parameters", "initial Platt height", "strict D admissibility", "full-height left edge",
                        "all region-(b) edges", "region-(c) monotonicity", "positive Arb margins"],
             "assumption_for_D_lt_1": "Global initial zero strip |Im z|<=D; not proved by this numeric sweep."}
    atomic_json(case / "batch_audit.json", audit)
    result["audit"] = str(case / "batch_audit.json")


def main() -> int:
    global OPTIONS, RUN, STATE
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-m", type=int, default=201)
    parser.add_argument("--max-m", type=int, default=300)
    parser.add_argument("--run-dir", type=Path)
    parser.add_argument("--search-timeout", type=int, default=1200)
    parser.add_argument("--gp-timeout", type=int, default=1800)
    parser.add_argument("--arb-timeout", type=int, default=1800)
    parser.add_argument("--max-tail-M1", type=int, default=20000000)
    parser.add_argument("--left-segments", type=int, default=4000)
    OPTIONS = parser.parse_args()
    if not (201 <= OPTIONS.min_m <= OPTIONS.max_m <= 400000):
        parser.error("This extension starts above the existing m<=200 table.")
    if min(OPTIONS.search_timeout, OPTIONS.gp_timeout, OPTIONS.arb_timeout, OPTIONS.left_segments) < 1:
        parser.error("Timeouts and mesh size must be positive")
    if not (GP.exists() and ARB_PY.exists() and VERIFY_DEPS.exists()):
        parser.error("Missing PARI/GP, Arb Python, or verification dependencies")
    RUN = (OPTIONS.run_dir or OUT / f"m{OPTIONS.min_m}_{OPTIONS.max_m}_checkpointed").resolve()
    RUN.mkdir(parents=True, exist_ok=True)
    lock = (RUN / "runner.lock").open("a+")
    try:
        fcntl.flock(lock.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        parser.error("A runner already owns this batch directory; no duplicate was started.")
    os.nice(5)
    initialize_inputs()
    frozen = RUN / "code"
    if (RUN / "batch_state.json").exists():
        STATE = json.loads((RUN / "batch_state.json").read_text())
    else:
        manifest = json.loads((RUN / "manifest.json").read_text())
        STATE = {"started_at": now(), "conductors": manifest["conductors"], "characters": manifest["characters"],
                 "D_values": list(DS), "results": [], "workers": 1,
                 "subranges": [[201, 250], [251, 300]] if manifest["conductors"] == [201, 300] else [manifest["conductors"]]}
    STATE.update(status="running", runner_pid=os.getpid(), active_child_pid=None)
    save_state()
    for signum in (signal.SIGTERM, signal.SIGINT):
        signal.signal(signum, interrupted)
    xmap = {(int(r["m"]), int(r["d"])): r for r in read_rows(RUN / "X_input.csv")}
    seeds = {(int(r["m"]), int(r["d"])): r for r in read_rows(RUN / "seed_input.csv")}
    spec = importlib.util.spec_from_file_location("certificate_driver", frozen / "27_certify_current_best_pairs_v5.py")
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    driver.CODE, driver.ROOT, driver.OUT = frozen, ROOT, RUN
    driver.GP, driver.ARB_PY, driver.VERIFY_DEPS = GP, ARB_PY, VERIFY_DEPS
    driver.run_logged = lambda command, *, cwd, env, log: run_logged(
        command, cwd=cwd, env={**clean_env(), **{k: v for k, v in env.items() if k.startswith("POLYMATH_") or k == "PYTHONPATH"}}, log=log)
    # certify_one expects the X table under OUT; use our frozen input rows.
    (RUN / "X_candidates_all.csv").write_bytes((RUN / "X_input.csv").read_bytes())
    gp_template = (frozen / "03_region_a.gp").read_text()
    total = len(STATE["characters"])*len(DS)
    for m, d in STATE["characters"]:
        if m == 251:
            print("Entering the second block: conductors 251..300", flush=True)
        seed = seeds[(m, d)]
        # Recover a better seed from this character's already completed D=1
        # certificate when resuming in the middle of its D-specific searches.
        completed_D1 = next((r for r in STATE["results"] if (r["m"], r["d"], r["D"]) == (m,d,"1") and r["status"].startswith("passed_")), None)
        if completed_D1:
            seed = {**seed, "t0": completed_D1["t0"], "y0": completed_D1["y0"], "lambda_L": completed_D1["lambda"], "P": str(completed_D1["P"])}
        for D in DS:
            if any((r["m"],r["d"],r["D"]) == (m,d,D) for r in STATE["results"]):
                continue
            case = RUN / f"m{m}_d{d}" / ("D_"+D.replace("/", "-"))
            case.mkdir(parents=True, exist_ok=True)
            STATE["active_case"] = {"m": m, "d": d, "D": D}
            save_state()
            print(f"[{len(STATE['results'])+1}/{total}] m={m}, d={d}, D={D}: search", flush=True)
            search_input, search_output = case / "search_input.json", case / "search_result.json"
            if not search_input.exists():
                atomic_json(search_input, {"m": m, "d": d, "D": D, "x_row": xmap[(m,d)],
                                           "seed": seed, "max_tail_M1": OPTIONS.max_tail_M1})
            rc = run_logged([str(ARB_PY), str(frozen / "31_search_one_checkpointed.py"),
                             "--input", str(search_input), "--output", str(search_output)],
                            cwd=ROOT, env=clean_env(), log=case / "search.log")
            search = json.loads(search_output.read_text()) if search_output.exists() else {}
            candidates = search.get("candidates", [])
            attempts = []
            chosen = None
            for index, row in enumerate(candidates[:3], 1):
                # A larger-D certificate covers the same exact pair at a
                # smaller D. Never reuse across characters, X, or parameters.
                old = next((r for r in STATE["results"]
                            if r["m"] == m and r["d"] == d and r["status"].startswith("passed_")
                            and Fraction(r["D"]) >= Fraction(D)
                            and all(Fraction(str(r[k])) == Fraction(str(row[k])) for k in ("t0","y0"))
                            and r.get("X") == xmap[(m,d)]["X_star_candidate"]), None)
                if old and Fraction(row["lambda"]) < Fraction(D)**2/2:
                    chosen = {**old, "D": D, "status": "passed_by_exact_subdomain_reuse", "source_D": old["D"],
                              "search": str(search_output), "reuse_reason": "Identical character, X, t0 and y0; certified larger-D domains contain the requested domains."}
                    break
                attempt = case / f"attempt_{index:02d}"
                driver.RUN_ROOT = attempt
                result_file = attempt / "attempt_result.json"
                if result_file.exists():
                    result = json.loads(result_file.read_text())
                else:
                    attempt.mkdir(parents=True, exist_ok=True)
                    try:
                        result = driver.certify_one(len(STATE["results"])+1, total, row, gp_template)
                        if result.get("status") == "passed_all_regions":
                            audit_certificate(result, row)
                    except Exception as exc:
                        result = {"m": m, "d": d, "D": D, "status": "failed_or_incomplete",
                                  "error": repr(exc), "attempt_dir": str(attempt)}
                    atomic_json(result_file, result)
                attempts.append(result)
                if result.get("status") == "passed_all_regions" and result.get("audit"):
                    chosen = {**result, "X": xmap[(m,d)]["X_star_candidate"], "P": int(row["P"]), "M1": int(row["tail_M1"]),
                              "lambda_decimal": float(Fraction(row["lambda"])), "search": str(search_output)}
                    break
            if chosen is None:
                chosen = {"m": m, "d": d, "D": D,
                          "status": "pending_no_full_certificate" if candidates else "no_candidate_in_bounded_search",
                          "search_returncode": rc, "search": str(search_output), "search_status": search.get("status", "search failed or timed out"),
                          "strip_bound": str(Fraction(D)**2/2), "attempts": len(attempts),
                          "note": "Finite-search outcome only; no assertion that a better pair cannot exist."}
            # A directly verified larger domain remains a valid fallback even
            # if the smaller-D upper-edge triangle estimate rejected its pair.
            # Retain it also when the new search only certified a worse pair.
            reusable = [r for r in STATE["results"]
                        if r["m"] == m and r["d"] == d and r["status"].startswith("passed_")
                        and Fraction(r["D"]) >= Fraction(D)
                        and r.get("X") == xmap[(m,d)]["X_star_candidate"]
                        and Fraction(r["lambda"]) < Fraction(D)**2/2]
            if reusable:
                old = min(reusable, key=lambda r: Fraction(r["lambda"]))
                if not chosen["status"].startswith("passed_") or Fraction(old["lambda"]) < Fraction(chosen["lambda"]):
                    chosen = {**old, "D": D, "status": "passed_by_exact_subdomain_reuse", "source_D": old["D"],
                              "search": str(search_output), "reuse_reason": "Identical character, X, t0 and y0; the certified larger domains contain the requested domains."}
            chosen["initial_strip_hypothesis"] = "classical D=1 strip" if D == "1" else f"assumed global initial strip |Im z|<={D}"
            chosen["finished_at"] = now()
            STATE["results"].append(chosen)
            save_state()
            if D == "1" and chosen["status"].startswith("passed_"):
                seed = {**seed, "t0": chosen["t0"], "y0": chosen["y0"], "lambda_L": chosen["lambda"], "P": str(chosen["P"])}
            print(f"  Outcome: {chosen['status']}; completed {len(STATE['results'])}/{total}", flush=True)
    STATE.update(status="completed", finished_at=now(), active_case=None, active_stage=None, active_child_pid=None)
    save_state()
    print(f"Batch completed. {STATE['passed_character_D_cases']}/{total} character/D cases have full numerical certificates.", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
