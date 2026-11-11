#!/usr/bin/env python3
"""Read-only integrity and coverage check for a run made by run_m400_reproduction.py."""
from __future__ import annotations

import argparse
import csv
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

from flint import arb, ctx


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def exact(text: str) -> Fraction:
    return Fraction(text)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def positive(value: str) -> bool:
    return bool(arb(value) > 0)


def check_run(run: Path, case_ids: list[str] | None = None) -> dict:
    """Validate saved records without modifying the run or evaluating L-functions."""
    ctx.prec = 256
    run = run.resolve(strict=True)
    root_manifest = json.loads((run / "run_manifest.json").read_text())
    worklist_path = run / "worklist.csv"
    require(sha256(worklist_path) == root_manifest["worklist_sha256"], "Frozen worklist hash changed.")
    with worklist_path.open(newline="", encoding="utf-8") as stream:
        all_rows = list(csv.DictReader(stream))
    rows = {row["case_id"]: row for row in all_rows}
    require(len(rows) == len(all_rows), "Duplicate case in frozen worklist.")
    selected = root_manifest["selected_case_ids"]
    require(len(selected) == len(set(selected)) and set(selected) <= rows.keys(),
            "Selected cases differ from frozen worklist.")
    if case_ids is not None:
        require(len(case_ids) == len(set(case_ids)) and set(case_ids) <= set(selected),
                "Requested cases are not selected in this run.")
        selected = case_ids
    require(bool(selected), "No cases selected.")
    results = []
    for case_id in selected:
        case = run / case_id
        state_path = case / "run_state.json"
        state = json.loads(state_path.read_text())
        row = rows[case_id]
        require(state["status"] == "passed_numerical_regions", f"Run did not pass: {case_id}.")
        producer_path = case / "producer_manifest.json"
        require(sha256(producer_path) == state["producer_manifest_sha256"],
                f"Producer manifest hash changed: {case_id}.")
        producer = json.loads(producer_path.read_text())
        for item in producer["inputs"]:
            path = case / item["path"]
            require(path.is_file() and sha256(path) == item["sha256"],
                    f"Frozen input hash mismatch: {case_id}/{item['path']}.")
        certificate = case / state["certificate"]
        require(sha256(certificate) == state["certificate_sha256"],
                f"Combined certificate hash changed: {case_id}.")
        combined = json.loads(certificate.read_text())
        require(combined["status"] == "passed_numerical_regions", f"Invalid composite status: {case_id}.")
        require((combined["m"], combined["d"]) == (int(row["m"]), int(row["d"])),
                f"Composite character mismatch: {case_id}.")
        for key in ("X", "t0", "y0", "q", "lambda_pair"):
            require(exact(str(combined[key])) == exact(row[key]),
                    f"Composite exact parameter mismatch ({key}): {case_id}.")
        require(row["target_cap"] in combined["caps"], f"Target cap missing: {case_id}.")
        require(state["effective_precision_bits"] == {"region_a": 256, "regions_bc": 256},
                f"Effective precision mismatch: {case_id}.")

        tag = f"m{row['m']}_d{row['d']}"
        # A direct calculation can store region (a) under parent/ as well.
        # The frozen producer inputs identify the layout used by composition.
        has_parent = any(item["path"] == "parent/selected_candidate.json"
                         for item in producer["inputs"])
        require(row["route"] != "parent_restriction" or has_parent,
                f"Missing frozen parent configuration: {case_id}.")
        parent_folder = "parent" if has_parent else "candidate"
        parent_dir = case / parent_folder
        candidate_dir = case / "candidate"
        a_path = parent_dir / f"arb_certification_{tag}" / f"certificate_{tag}.json"
        left_path = candidate_dir / f"arb_certification_{tag}" / f"left_edge_full_{tag}.json"
        bc_path = candidate_dir / f"arb_certification_{tag}" / f"regions_bc_certificate_{tag}.json"
        blocks_path = candidate_dir / f"arb_certification_{tag}" / f"region_b_blocks_arb_{tag}.csv"
        expected_components = {"region_a": a_path, "full_left_edge": left_path,
                               "regions_bc": bc_path}
        require(set(combined["components"]) == set(expected_components),
                f"Certificate component set mismatch: {case_id}.")
        for name, path in expected_components.items():
            item = combined["components"][name]
            require(item["path"] == str(path.relative_to(case)),
                    f"Certificate component path mismatch: {case_id}/{name}.")
            require(path.is_file() and sha256(path) == item["sha256"],
                    f"Certificate component hash mismatch: {case_id}/{name}.")
        a, left, bc = [json.loads(path.read_text()) for path in (a_path, left_path, bc_path)]
        require(a["status"] == left["status"] == bc["status"] == "passed",
                f"A component status is not passed: {case_id}.")
        require((a["m"], a["d"], a["X"]) ==
                (int(row["m"]), int(row["d"]), row["X"]), f"Region-(a) identity mismatch: {case_id}.")
        require(a["precision_bits"] == left["precision_bits"] == bc["precision_bits"] == 256,
                f"Component precision mismatch: {case_id}.")
        ra = a["region_a"]
        require(ra["all_polygon_windings_isolate_zero"]
                and ra["all_endpoint_and_moving_time_margins_positive"]
                and ra["all_positive_width_stripes_enumerated_with_Arb"],
                f"Region-(a) coverage flags failed: {case_id}.")
        a_margin = ra["minimum_moving_time_interval_margin_lower"]
        require(positive(a_margin), f"Region-(a) margin is not positive: {case_id}.")
        le = left["left_edge"]
        require(le["full_height_certified"]
                and exact(le["y_lower_exact"]) == exact(row["y0"])
                and exact(le["y_upper_exact"]) == exact(row["target_cap"]),
                f"Full target left edge is not covered: {case_id}.")
        rb, rc = bc["region_b"], bc["region_c"]
        require(rb["all_four_edges_certified"] and rc["monotonicity_condition_1"]
                and rc["monotonicity_condition_2"], f"Region-(b)/(c) flags failed: {case_id}.")
        b_margin = rb["minimum_bottom_edge_clearance_lower"]
        c_margin = rc["claim_c_clearance_lower"]
        require(positive(b_margin) and positive(c_margin),
                f"A region-(b)/(c) margin is not positive: {case_id}.")
        require(int(rb["M_range"][0]) == int(le["M"])
                and int(rb["M_range"][1]) == int(row["M1"]),
                f"Finite block range endpoints mismatch: {case_id}.")
        with blocks_path.open(newline="", encoding="utf-8") as stream:
            blocks = list(csv.DictReader(stream))
        require(len(blocks) == rb["blocks_certified"] and blocks,
                f"Finite block count mismatch: {case_id}.")
        for i, block in enumerate(blocks):
            require(positive(block["top_clearance_lower"])
                    and positive(block["bottom_clearance_lower"]),
                    f"Nonpositive finite-block margin: {case_id}, row {i}.")
            if i:
                require(int(block["Mlo"]) == int(blocks[i-1]["Mhi"]) + 1,
                        f"Gap between finite M blocks: {case_id}, row {i}.")
        require(int(blocks[0]["Mlo"]) == int(le["M"])
                and int(blocks[-1]["Mhi"]) == int(row["M1"]),
                f"Finite-block endpoints do not match: {case_id}.")
        stages = state["stages"]
        require(bool(stages) and all(stage["status"] == "passed" and stage["returncode"] == 0 for stage in stages),
                f"A subprocess failed: {case_id}.")
        results.append({
            "case_id": case_id, "m": int(row["m"]), "d": int(row["d"]),
            "target_cap": row["target_cap"], "lambda_pair": row["lambda_pair"],
            "finite_M_blocks": len(blocks), "region_a_margin_lower_interval": a_margin,
            "region_b_bottom_margin_lower_interval": b_margin,
            "region_c_margin_lower_interval": c_margin,
            "stage_seconds": {stage["name"]: stage["elapsed_seconds"] for stage in stages},
            "effective_precision_bits": state["effective_precision_bits"],
            "certificate_sha256": state["certificate_sha256"],
            "frozen_inputs_checked": len(producer["inputs"]),
        })
        print(f"PASS {case_id}: caps={combined['caps']}, blocks={len(blocks)}, "
              f"precisions=256/256, hashes={len(producer['inputs'])}")
    return {
        "status": "passed", "run_root": str(run),
        "selected_groups": len(results), "passed_groups": len(results),
        "check_kind": "saved_record_validation",
        "recomputed_intervals": False,
        "checker_sha256": sha256(Path(__file__)),
        "limitations": [
            "This checks saved records and hashes; it does not rerun the interval computations.",
            "The historical PARI/GP meshes were reused only as subdivision inputs.",
            "It does not prove the manuscript's analytic estimates or a global initial-strip hypothesis.",
            "The runner records sampled RSS in run_state.json; this checker does not independently validate memory sampling.",
        ],
        "groups": results,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path, help="Directory of an existing run.")
    parser.add_argument("--case-id", action="append", dest="case_ids",
                        help="Check only this selected case; repeat to check a subset.")
    parser.add_argument("--output", type=Path,
                        help="Write a NEW JSON report outside the source run. Default: stdout.")
    args = parser.parse_args()
    if args.output:
        output = args.output.resolve()
        run = args.run.resolve()
        require(output != run and run not in output.parents,
                "The report must be outside the source run.")
        require(not output.exists(), "Refusing to overwrite an existing report.")
    report = check_run(args.run, args.case_ids)
    payload = json.dumps(report, indent=2) + "\n"
    if args.output:
        with args.output.open("x", encoding="utf-8") as stream:
            stream.write(payload)
        print(f"Saved record-validation report: {args.output}")
    else:
        print(payload, end="")


if __name__ == "__main__":
    main()
