#!/usr/bin/env python3
"""Search and verify improved bounds for reference pairs at or above 9/32.

Run with the numerics environment and --output /path/to/new/run. Use --plan
to list the characters, and --resume with the same output to continue.
comparison.csv contains verified values or the baseline strip bound.
result.json records each finite search and verification attempt.
The minimum gain does not apply when a candidate first crosses below 9/32.
"""

import argparse
from contextlib import nullcontext
import csv
import fcntl
from fractions import Fraction
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parents[1]
STRIP_BOUND = Fraction(9, 32)
DEFAULT_MIN_GAIN = Fraction(1, 10000)
PROFILES = (
    ("coarse", ("--t-step", ".005", "--y-step", ".005", "--t-radius", ".04")),
    ("fine", ("--t-step", ".001", "--y-step", ".0025", "--t-radius", ".008")),
)
COMPARISON_FIELDS = [
    "m", "d", "reference_D1", "previous_D34", "best_verified_D1",
    "D1_t0", "D1_y0", "D1_X", "D1_P", "D1_evidence",
    "best_D34_or_strip", "D34_t0", "D34_y0", "D34_X", "D34_P", "D34_evidence",
]


def bound(row):
    return Fraction(row["t0"]) + Fraction(row["y0"]) ** 2 / 2


def qualifies(value, current, min_gain):
    crosses_strip = current >= STRIP_BOUND > value
    return value < current and (crosses_strip or current - value >= min_gain)


def targets(root):
    configs = json.loads((root / "inputs/paper_parameters.json").read_text())["cases"]
    references = {}
    alternatives = {}
    with (root / "results/verified_pairs.csv").open(newline="") as stream:
        for row in csv.DictReader(stream):
            cap = row["target_cap"]
            if cap not in row["covered_caps"].split(";"):
                continue
            config = configs[row["case_id"]]
            if any(Fraction(row[key]) != Fraction(config[key]) for key in ("m", "d", "X", "t0", "y0")):
                raise ValueError(f"Baseline input mismatch for {row['case_id']}")
            row["P"] = config.get("Euler_prime_cutoff", max(config["Euler_primes"], default=2))
            if cap == "1":
                references[row["case_id"]] = row
            elif cap == "3/4":
                d = int(row["d"])
                if d not in alternatives or bound(row) < bound(alternatives[d]):
                    alternatives[d] = row
    selected = [references[key] for key, row in configs.items()
                if key.startswith("D1_") and bound(row) >= STRIP_BOUND]
    return [(row, alternatives.get(int(row["d"])))
            for row in sorted(selected, key=lambda row: (int(row["m"]), int(row["d"])))]


def csv_file(path, rows):
    with path.open("x", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def run(root, folder, script, logfile, *args):
    started = time.monotonic()
    with (folder / logfile).open("x") as log:
        result = subprocess.run(
            [sys.executable, "-u", str(root / script), *map(str, args)],
            cwd=root, stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT,
        )
    return result.returncode, round(time.monotonic() - started, 3)


def refine(root, folder, reference, anchor, cap, profile, options):
    folder.mkdir()
    m, d = reference["m"], reference["d"]
    x_csv, seed_csv, result_csv = (folder / name for name in ("X.csv", "seed.csv", "screen.csv"))
    csv_file(x_csv, [dict(m=m, d=d, X_star_candidate=anchor["X"])])
    cutoff = anchor["P"]
    csv_file(seed_csv, [dict(m=m, d=d, t0=anchor["t0"], y0=anchor["y0"],
                            lambda_L=str(bound(anchor)), P=cutoff)])
    code, seconds = run(
        root, folder, "search/15_refine_best_pairs_by_D.py", "screen.log",
        "--min-m", m, "--max-m", m, "--D", cap, "--x-csv", x_csv,
        "--seed-csv", seed_csv, "--output", result_csv, "--workers", 1,
        "--P-menu", "5,7,11", "--tail-margin-target", ".01", *options,
    )
    if code:
        return dict(profile=profile, status="screen_failed", screen_seconds=seconds), None
    with result_csv.open(newline="") as stream:
        row = next(csv.DictReader(stream), None)
    status = "screen_candidate" if row and row.get("t0") else "no_screen_candidate"
    return dict(profile=profile, status=status, screen_seconds=seconds), (
        {**row, "X": anchor["X"]} if status == "screen_candidate" else None
    )


def verify(root, folder, reference, cap, candidate, gp):
    # Platt covers |Im s| <= 10^8/m, and |Im s| = x/2.
    if not 0 < Fraction(candidate["X"]) * int(reference["m"]) <= 2 * 10**8:
        return dict(status="initial_height_out_of_range")
    config = folder / "selected_candidate.json"
    code, _ = run(
        root, folder, "search/03_export_gp_config.py", "export.log",
        "--m", reference["m"], "--d", reference["d"], "--D", cap,
        "--x-csv", folder / "X.csv", "--parameters-csv", folder / "screen.csv",
        "--json-output", config, "--gp-output", folder / "selected_candidate.gp",
    )
    if code:
        return dict(status="export_failed")
    exported = json.loads(config.read_text())
    if (any(Fraction(exported[key]) != Fraction(candidate[key]) for key in ("X", "t0", "y0"))
            or Fraction(exported["D_cap"]) != Fraction(cap)
            or any(int(exported[key]) != int(reference[key]) for key in ("m", "d"))):
        return dict(status="exported_parameters_mismatch")
    experiment = folder / "experiment"
    code, seconds = run(root, folder, "scripts/run_from_parameters.py", "experiment.log",
                        "--config", config, "--output", experiment, "--gp", gp)
    if code:
        return dict(status="verification_failed", verification_seconds=seconds)
    code, check_seconds = run(root, folder, "scripts/check_experiment.py", "check.json", experiment)
    if code:
        return dict(status="record_check_failed", verification_seconds=seconds)
    record = json.loads((folder / "check.json").read_text())
    if (record["status"] != "passed" or cap not in record["caps"]
            or Fraction(record["lambda_pair"]) != bound(candidate)):
        return dict(status="record_check_failed", verification_seconds=seconds)
    return dict(status="verified", verification_seconds=seconds, check_seconds=check_seconds,
                **{key: record[key] for key in ("lambda_pair", "caps", "source_certificate_sha256")})


def search_case(root, folder, reference, alternative, gp, min_gain):
    best_1 = bound(reference)
    best_34 = bound(alternative) if alternative else STRIP_BOUND
    selected_34 = alternative or {}
    baseline = "numerics/results/verified_pairs.csv#"
    result = dict(m=reference["m"], d=reference["d"], reference_D1=str(best_1),
                  previous_D34=str(best_34), attempts=[], D1_evidence=baseline + reference["case_id"],
                  D34_evidence=baseline + alternative["case_id"] if alternative else "strip_bound")
    anchor_1 = reference
    screened_1 = reference
    for cap in ("1", "3/4"):
        if cap == "1":
            anchor = reference
        else:
            anchor = min((screened_1, anchor_1, selected_34 or reference), key=bound)
        fallback = anchor_1 if cap == "1" else (selected_34 or anchor_1)
        seen = set()
        for profile, options in PROFILES:
            attempt = folder / ("D1_" if cap == "1" else "D34_") / profile
            attempt.parent.mkdir(exist_ok=True)
            report, candidate = refine(root, attempt, reference, anchor, cap, profile, options)
            report.update(D=cap, path=str(attempt.relative_to(folder)))
            result["attempts"].append(report)
            if candidate:
                anchor = candidate
                value = bound(candidate)
                if cap == "1" and value < bound(screened_1):
                    screened_1 = candidate
                report.update({key: candidate[key] for key in ("X", "t0", "y0", "P")})
                report["candidate_lambda"] = str(value)
                identity = tuple(candidate[key] for key in ("X", "t0", "y0", "P"))
                threshold = best_1 if cap == "1" else best_34
                if identity not in seen and qualifies(value, threshold, min_gain):
                    seen.add(identity)
                    report.update(verify(root, attempt, reference, cap, candidate, gp))
                    if report["status"] == "verified":
                        if cap == "1":
                            best_1, anchor_1 = value, candidate
                            result["D1_evidence"] = report["path"]
                        if "3/4" in report["caps"] and value < best_34:
                            best_34, selected_34 = value, candidate
                            result["D34_evidence"] = report["path"]
                    else:
                        anchor = fallback
                else:
                    report["status"] = "already_tried" if identity in seen else "below_minimum_gain"
            print(f"{reference['d']} D={cap} {profile}: {report['status']}", flush=True)
    result.update(best_verified_D1=str(best_1), best_D34_or_strip=str(best_34))
    for cap, chosen in (("D1", anchor_1), ("D34", selected_34)):
        for key in ("t0", "y0", "X", "P"):
            result[f"{cap}_{key}"] = chosen.get(key, "")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--gp", default="gp")
    parser.add_argument("--wait-lock", type=Path, help="Wait for an existing local campaign lock.")
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--resume", action="store_true", help="Skip finished characters in an existing campaign.")
    parser.add_argument("--min-gain", type=Fraction, default=DEFAULT_MIN_GAIN,
                        help="Minimum decrease worth verifying, except for a first crossing below 9/32.")
    args = parser.parse_args()
    if args.min_gain < 0:
        parser.error("--min-gain must be nonnegative.")
    selected = targets(ROOT)
    print(f"{len(selected)} targets; {sum(bool(alt) for _, alt in selected)} "
          "already have a verified alternative.", flush=True)
    if args.plan:
        print(" ".join(str(row["d"]) for row, _ in selected))
        return
    if args.output is None:
        parser.error("--output is required for a campaign.")
    output = args.output.resolve()
    if output == ROOT or ROOT in output.parents:
        parser.error("Choose an output directory outside the numerics package.")
    frozen = output / "numerics"
    settings = output / "campaign.json"
    if args.resume:
        if not frozen.is_dir() or not settings.is_file():
            parser.error("--resume needs an existing campaign with frozen sources.")
        min_gain = Fraction(json.loads(settings.read_text())["min_gain"])
    else:
        min_gain = args.min_gain
        output.mkdir(parents=True)
        for directory in ("inputs", "results", "search", "scripts", "mesh_generation", "src"):
            shutil.copytree(ROOT / directory, frozen / directory,
                            ignore=shutil.ignore_patterns("__pycache__", "output"))
        settings.write_text(json.dumps({"min_gain": str(min_gain)}, indent=2) + "\n")
    lock_context = args.wait_lock.open("a") if args.wait_lock else nullcontext()
    with lock_context as lock, (output / ".lock").open("a") as own_lock:
        fcntl.flock(own_lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        if lock is not None:
            print(f"Waiting for {args.wait_lock}", flush=True)
            fcntl.flock(lock, fcntl.LOCK_EX)
        gp = shutil.which(args.gp)
        if not gp:
            parser.error("PARI/GP not found. Supply --gp /path/to/gp.")
        if gp == "/tmp/polymath-pari-gp/bin/gp" and Path("/opt/anaconda3/lib").is_dir():
            os.environ.setdefault("DYLD_FALLBACK_LIBRARY_PATH", "/opt/anaconda3/lib")
        version = subprocess.check_output([gp, "--version-short"], text=True).strip()
        print(f"PARI/GP {version}; Python {sys.version}", flush=True)
        selected = targets(frozen)
        with (output / "comparison.csv").open("w", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=COMPARISON_FIELDS)
            writer.writeheader()
            for index, (reference, alternative) in enumerate(selected, 1):
                print(f"[{index}/{len(selected)}] d={reference['d']}", flush=True)
                case = output / f"m{reference['m']}_d{reference['d']}"
                case.mkdir(exist_ok=True)
                final = case / "result.json"
                if final.is_file():
                    result = json.loads(final.read_text())
                else:
                    attempt = Path(tempfile.mkdtemp(prefix="attempt-", dir=case))
                    result = search_case(frozen, attempt, reference, alternative, gp, min_gain)
                    result["attempt_directory"] = attempt.name
                    for cap in ("D1", "D34"):
                        evidence = result[f"{cap}_evidence"]
                        if evidence.startswith(("D1_/", "D34_/")):
                            result[f"{cap}_evidence"] = str((attempt / evidence / "experiment/combined_certificate.json").relative_to(output))
                    checkpoint = attempt / "result.json"
                    checkpoint.write_text(json.dumps(result, indent=2) + "\n")
                    checkpoint.replace(final)
                writer.writerow({key: result[key] for key in COMPARISON_FIELDS})
                stream.flush()


if __name__ == "__main__":
    main()
