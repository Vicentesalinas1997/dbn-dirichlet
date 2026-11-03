#!/usr/bin/env python3
"""Check the saved evidence for the m <= 40 numerical pilot.

This is a read-only audit of certificates, run records, hashes, exact
parameters, cap routes, and saved Arb intervals.  It does not recompute the
Dirichlet sums or rerun any of the numerical verifiers.
"""
from __future__ import annotations

import csv
import hashlib
import json
from fractions import Fraction
from pathlib import Path

from flint import arb, ctx

ROOT = Path(__file__).resolve().parents[1]
PLAN = ROOT / "numerical/manifests/cap_plan_m040.csv"
PROVENANCE = ROOT / "numerical/manifests/pilot_m040_provenance.csv"
COMPARISON = ROOT / "numerical/validation/comparison_m040_20261028.csv"


def read_csv(path: Path) -> list[dict[str, str]]:
    with path.open(newline="", encoding="utf-8") as stream:
        return list(csv.DictReader(stream))


def read_json(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def verify_run(row: dict[str, str], comparison: dict[str, str],
               provenance: dict[str, str]) -> tuple[dict, dict]:
    m, d = int(row["m"]), int(row["d"])
    cert_path = (ROOT / comparison["new_run"]).resolve()
    require(ROOT in cert_path.parents and cert_path.is_file(),
            f"Missing or out-of-repository combined certificate for m={m}, d={d}.")
    run = cert_path.parent
    state_path = run / "run_state.json"
    producer_path = run / "producer_manifest.json"
    require(state_path.is_file() and producer_path.is_file(),
            f"Missing run state or producer manifest for m={m}, d={d}.")
    state, producer, cert = (read_json(state_path), read_json(producer_path),
                             read_json(cert_path))

    require(cert.get("status") == "passed_numerical_regions",
            f"Combined certificate did not pass for m={m}, d={d}.")
    require((cert.get("m"), cert.get("d")) == (m, d),
            f"Certificate character does not match plan for m={m}, d={d}.")
    for key in ("t0", "y0", "lambda_pair", "q"):
        require(cert.get(key) == row[key] == comparison[f"exact_{key}"],
                f"Exact parameter {key} mismatch for m={m}, d={d}.")
    require(state.get("status") == "passed_numerical_regions",
            f"Run state is not terminal-passed for m={m}, d={d}.")
    require(state.get("certificate") == cert_path.name,
            f"Run state points to the wrong certificate for m={m}, d={d}.")
    require(state.get("certificate_sha256") == sha256(cert_path),
            f"Combined certificate hash mismatch for m={m}, d={d}.")
    require(all(stage.get("status") == "passed" and stage.get("returncode") == 0
                for stage in state.get("stages", [])),
            f"A numerical stage did not pass for m={m}, d={d}.")
    require(bool(state.get("stages")), f"No numerical stages recorded for m={m}, d={d}.")

    # Check that every frozen input and every certificate component is intact.
    for item in producer.get("inputs", []):
        frozen = (run / item["path"]).resolve()
        require(ROOT in frozen.parents and frozen.is_file(),
                f"Missing frozen input {item['path']} for m={m}, d={d}.")
        require(sha256(frozen) == item["sha256"],
                f"Frozen input hash mismatch at {item['path']}.")
    for item in cert.get("components", {}).values():
        component = (run / item["path"]).resolve()
        require(ROOT in component.parents and component.is_file(),
                f"Missing certificate component {item['path']} for m={m}, d={d}.")
        require(sha256(component) == item["sha256"],
                f"Certificate component hash mismatch at {item['path']}.")

    require(cert.get("region_a_precision_bits") == 256 and
            cert.get("regions_bc_precision_bits") == 256,
            f"Unexpected Arb precision for m={m}, d={d}.")
    require(comparison["region_a_precision_bits"] == "256" and
            comparison["regions_bc_precision_bits"] == "256",
            f"Comparison table precision mismatch for m={m}, d={d}.")
    require(str(cert.get("finite_M_blocks")) == comparison["new_blocks"] ==
            comparison["old_blocks"],
            f"Finite-block count mismatch for m={m}, d={d}.")

    old_path = (ROOT / provenance["resolved_certificate_path"]).resolve()
    require(ROOT in old_path.parents and old_path.is_file(),
            f"Missing historical comparison certificate for m={m}, d={d}.")
    old = read_json(old_path)
    require(old.get("status") in {"passed", "passed_by_composition"} and
            (old.get("m"), old.get("d")) == (m, d),
            f"Historical certificate identity/status mismatch for m={m}, d={d}.")
    require(old.get("t0") == row["t0"] and old.get("y0") == row["y0"],
            f"Historical exact parameters mismatch for m={m}, d={d}.")
    old_lambda = old.get("lambda_pair", old.get("lambda"))
    require(old_lambda is None or old_lambda == row["lambda_pair"],
            f"Historical lambda does not match the exact plan for m={m}, d={d}.")

    if "minimum_moving_time_interval_margin_lower" in old["region_a"]:
        old_region_a = old["region_a"]["minimum_moving_time_interval_margin_lower"]
    else:
        old_region_a = old["region_a"]["minimum_parent_moving_time_margin"]
    if "region_b" in old["region_b_c"]:
        old_region_b = old["region_b_c"]["region_b"]["minimum_bottom_edge_clearance_lower"]
        old_region_c = old["region_b_c"]["region_c"]["claim_c_clearance_lower"]
        old_blocks = old["region_b_c"]["region_b"]["blocks_certified"]
    else:
        old_region_b = old["region_b_c"]["minimum_bottom_edge_clearance_lower"]
        old_region_c = old["region_b_c"]["region_c_clearance_lower"]
        old_blocks = old["region_b_c"]["blocks_certified"]
    require(str(old_blocks) == comparison["old_blocks"],
            f"Historical block count mismatch for m={m}, d={d}.")

    old_margins = {
        "region_a": old_region_a,
        "region_b": old_region_b,
        "region_c": old_region_c,
    }
    new_margins = {
        "region_a": cert["region_a_minimum_margin"],
        "region_b": cert["region_b_minimum_bottom_margin"],
        "region_c": cert["region_c_margin"],
    }
    columns = {
        "region_a": ("old_region_a_margin", "new_region_a_margin", "region_a_overlap"),
        "region_b": ("old_region_b_bottom_margin", "new_region_b_bottom_margin", "region_b_overlap"),
        "region_c": ("old_region_c_margin", "new_region_c_margin", "region_c_overlap"),
    }
    for name, (old_column, new_column, overlap_column) in columns.items():
        old_ball, new_ball = arb(old_margins[name]), arb(new_margins[name])
        require(old_ball.overlaps(new_ball),
                f"Old and new {name} margins do not overlap for m={m}, d={d}.")
        require(arb(comparison[old_column]).overlaps(old_ball),
                f"Comparison table old {name} margin does not match its certificate.")
        require(arb(comparison[new_column]).overlaps(new_ball),
                f"Comparison table new {name} margin does not match its certificate.")
        require(comparison[overlap_column] == "True",
                f"Comparison table has an incorrect {name} overlap flag.")
    return cert, old


def main() -> None:
    ctx.prec = 256
    plan = read_csv(PLAN)
    comparisons = read_csv(COMPARISON)
    provenance_rows = read_csv(PROVENANCE)
    require(len(plan) == len(comparisons) == 26,
            "Expected exactly 26 character rows in both pilot tables.")
    key = lambda r: (r["m"], r["d"])
    require(len({key(row) for row in plan}) == 26 and
            {key(row) for row in plan} == {key(row) for row in comparisons},
            "The pilot and comparison tables do not contain the same 26 characters.")
    provenance = {key(row): row for row in provenance_rows if row["D"] == "1"}
    require(len(provenance) == 26, "Expected one historical D=1 certificate per character.")

    fresh = sum(row["current_replay_status"] == "fresh_interval_recheck_20261028"
                for row in plan)
    references = sum(row["current_replay_status"] == "replayed_20261028_summary_matches"
                     for row in plan)
    included = 0
    strip = 0
    comp_by_key = {key(row): row for row in comparisons}
    for row in plan:
        m, d = int(row["m"]), int(row["d"])
        require(key(row) in provenance, f"No historical D=1 certificate for m={m}, d={d}.")
        lam, q = Fraction(row["lambda_pair"]), Fraction(row["q"])
        require(q == 2 * lam, f"Exact q=2 lambda identity failed for m={m}, d={d}.")
        if row["D34_route"] == "reuse_D1_by_inclusion":
            included += 1
            require(q < Fraction(9, 16), f"D=3/4 inclusion condition failed for m={m}, d={d}.")
        elif row["D34_route"] == "strip_bound_only_no_pair_retained":
            strip += 1
            require(lam > Fraction(9, 32), f"Strip-bound route is not stronger for m={m}, d={d}.")
        else:
            raise ValueError(f"Unknown D=3/4 route for m={m}, d={d}: {row['D34_route']}")
        verify_run(row, comp_by_key[key(row)], provenance[key(row)])

    require(fresh == 24 and references == 2 and included == 18 and strip == 8,
            "Pilot status or cap-route totals differ from the documented 24/2 and 18/8 split.")
    print("PASS: all 26 saved D=1 numerical runs, frozen inputs, certificates, and component hashes.")
    print("PASS: all 78 saved historical/fresh Arb margin pairs overlap; finite block counts match.")
    print("PASS: exact parameter identities and D=3/4 routes (18 inclusions, 8 strip bounds).")
    print("Scope: read-only audit of saved evidence; no numerical verifier was rerun.")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, OSError, ValueError, json.JSONDecodeError) as error:
        raise SystemExit(f"FAIL: {error}") from error
