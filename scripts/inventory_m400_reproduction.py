#!/usr/bin/env python3
"""Inventory the m <= 400 reproduction work; never run a numerical verifier.

Reads retained exact parameters, the historical case index and the completed
m <= 40 pilot index. Writes a new output directory, refusing to overwrite one.
File presence and exact arithmetic are not interval certification.
"""
from __future__ import annotations

import argparse
from collections import Counter
import csv
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def rows(path: Path) -> list[dict[str, str]]:
    with path.open(newline="", encoding="utf-8") as stream:
        return list(csv.DictReader(stream))


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def resolve(origin: str) -> Path | None:
    if not origin:
        return None
    for path in (ROOT / origin, ROOT / "historical/workspace" / origin):
        if path.is_file():
            return path
    return None


def relative(path: Path | None) -> str:
    return str(path.relative_to(ROOT)) if path is not None else ""


def write_csv(path: Path, data: list[dict]) -> None:
    with path.open("x", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(data[0]))
        writer.writeheader()
        writer.writerows(data)


def squarefree(n: int) -> bool:
    return all(n % (p * p) for p in range(2, int(n**0.5) + 1))


def fundamental(d: int) -> bool:
    return (d % 4 == 1 and squarefree(abs(d))) or (
        d % 4 == 0 and (d // 4) % 4 in (2, 3) and squarefree(abs(d // 4)))


def inputs(case: dict, table: dict, fallback: str = "") -> dict:
    config = resolve(case["config_origin"]) or resolve(fallback)
    cert = resolve(case["certificate_origin"])
    require(config is not None and cert is not None,
            f"Missing historical config or certificate: {case['case']}")
    obj = json.loads(config.read_text(encoding="utf-8"))
    require((int(obj["m"]), int(obj["d"])) == (int(table["m"]), int(table["d"])),
            f"Character mismatch: {config}")
    for key in ("t0", "y0", "X"):
        require(F(obj[key]) == F(table[key]), f"Exact {key} mismatch: {config}")
    require(int(obj["M1"]) == int(table["M1"]), f"M1 mismatch: {config}")
    mesh = config.parent / "gp_region_a_full_boundary_time"
    m, d = table["m"], table["d"]
    boundary = mesh / f"boundary_time_m{m}_d{d}.csv"
    summary = mesh / f"summary_boundary_time_m{m}_d{d}.csv"
    left = config.parent / f"arb_certification_m{m}_d{d}" / "left_edge_full_arb_certificate.csv"
    return {
        "config": relative(config), "certificate": relative(cert),
        "source_cap": obj.get("D_cap", obj.get("D", "")),
        "boundary_mesh_present": boundary.is_file(),
        "summary_mesh_present": summary.is_file(),
        "left_edge_subdivision_record_present": left.is_file(),
        "configuration_status": case["configuration_status"],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True,
                        help="New output directory; existing paths are refused.")
    args = parser.parse_args()
    out = args.output if args.output.is_absolute() else ROOT / args.output
    require(not out.exists(), f"Output already exists: {out}")
    source_paths = [ROOT / path for path in (
        "tables/retained_pairs_D1_D34.csv", "audit/cases.csv",
        "numerical/manifests/cap_plan_m040.csv",
        "numerical/validation/comparison_m040_20261028.csv",
        "audit/submitted_version_20261022/source.txt")]
    retained, historical, pilot, comparisons = map(rows, source_paths[:4])
    index = {(r["d"], r["D"]): r for r in historical}
    pilot_index = {r["d"]: r for r in pilot}
    fresh = {r["d"]: r for r in comparisons}
    d1 = {r["d"]: r for r in retained if r["D"] == "1"}
    d34 = {r["d"]: r for r in retained if r["D"] == "3/4"}
    expected = {d for d in range(-400, 401) if 3 <= abs(d) <= 400 and fundamental(d)}
    require(len(retained) == 484 and len(d1) == len(d34) == 242,
            "Expected 484 rows and 242 distinct characters per cap")
    require({int(d) for d in d1} == {int(d) for d in d34} == expected,
            "Character list differs from fundamental discriminants")
    base_rows, variant_rows = [], []
    routes = Counter()
    for key, base in sorted(d1.items(), key=lambda item: (int(item[1]["m"]), int(item[0]))):
        t, y = F(base["t0"]), F(base["y0"])
        lam = t + y * y / 2
        require(base["passed"] == "True" and lam == F(base["lambda"]) and 2 * lam < 1,
                f"Reference arithmetic/admissibility mismatch: {key}")
        info = inputs(index[(key, "1")], base,
                      pilot_index.get(key, {}).get("resolved_D1_config_path", ""))
        target = d34[key]
        if target["passed"] != "True":
            require(F(target["U_D"]) == F(9, 32), f"Incorrect strip fallback: {key}")
            route = "conditional_strip_only"
        else:
            target_lam = F(target["t0"]) + F(target["y0"]) ** 2 / 2
            require(target_lam == F(target["lambda"]) < F(9, 32),
                    f"Target-cap arithmetic mismatch: {key}")
            same = all(F(base[k]) == F(target[k]) for k in ("t0", "y0", "X", "M1", "M_a"))
            route = "reuse_D1_domain_check_pending" if same else "separate_parameter_verification_pending"
            if not same:
                variant_info = inputs(index[(key, "3/4")], target)
                variant_rows.append({
                    "m": target["m"], "d": key, "target_cap": "3/4",
                    "t0": target["t0"], "y0": target["y0"],
                    "lambda_pair": str(target_lam), "q": str(2 * target_lam),
                    "X": target["X"], "M1": target["M1"], "M_a": target["M_a"],
                    "new_improvement_over_strip": lam >= F(9, 32),
                    "fresh_reproduction_status": "pending", **variant_info})
        routes[route] += 1
        replay = fresh.get(key)
        if replay:
            require(all(F(replay[f"exact_{k}"]) == F(str(v)) for k, v in
                        (("t0", t), ("y0", y), ("lambda_pair", lam), ("q", 2 * lam))),
                    f"Pilot parameter mismatch: {key}")
            require((ROOT / replay["new_run"]).is_file(), f"Missing pilot certificate: {key}")
        base_rows.append({
            "m": base["m"], "d": key, "t0": str(t), "y0": str(y),
            "lambda_pair": str(lam), "q": str(2 * lam), "X": base["X"],
            "M1": base["M1"], "M_a": base["M_a"],
            "reference_pair_improves_D34_strip": lam < F(9, 32),
            "D34_retained_route": route,
            "fresh_reproduction_status": "pilot_record_checked" if replay else "pending",
            "fresh_certificate": replay["new_run"] if replay else "",
            **info})
    counts = {
        "reference_characters": len(base_rows),
        "distinct_conductors": len({r["m"] for r in base_rows}),
        "appendix_comparison_rows": len(retained),
        "D1_pilot_records": len(fresh), "D1_remaining": len(base_rows) - len(fresh),
        "reference_pairs_below_9_32": sum(r["reference_pair_improves_D34_strip"] for r in base_rows),
        "D34_same_reference_parameters": routes["reuse_D1_domain_check_pending"],
        "D34_distinct_parameter_groups": len(variant_rows),
        "D34_new_improvements_over_strip": sum(r["new_improvement_over_strip"] for r in variant_rows),
        "D34_strip_only": routes["conditional_strip_only"],
        "distinct_parameter_groups": len(base_rows) + len(variant_rows),
        "remaining_parameter_groups": len(base_rows) + len(variant_rows) - len(fresh),
    }
    summary = {
        "scope": "Exact arithmetic and local file-presence inventory, not a numerical rerun",
        "counts": counts,
        "D1_conductor_bands": dict(Counter(
            "3-40" if int(r["m"]) <= 40 else "41-100" if int(r["m"]) <= 100 else
            "101-200" if int(r["m"]) <= 200 else "201-300" if int(r["m"]) <= 300 else
            "301-400" for r in base_rows)),
        "extra_variant_without_new_strip_improvement": [r["d"] for r in variant_rows
                                                        if not r["new_improvement_over_strip"]],
        "special_composition_cases": [r["d"] for r in base_rows
                                      if "composed" in r["configuration_status"]],
        "sources": [{"path": relative(p), "sha256": hashlib.sha256(p.read_bytes()).hexdigest()}
                    for p in source_paths],
        "pilot_record_check": "Run scripts/check_m040_numeric_pilot.py for the saved-evidence checks",
        "limits": ["No Arb/Acb verifier was executed by this inventory.",
                   "File presence is not historical producer provenance or interval validity.",
                   "Reusing a D=1 result requires the full domain-inclusion check, not only q<9/16.",
                   "D34 results retain the manuscript's global initial-strip hypothesis.",
                   "The m7 composition has separate parent inputs; absence beside its target config is not data loss.",
                   "The d=-111 variant is recorded under cap 5/6 and needs a checked restriction to 3/4."]}
    out.mkdir(parents=True, exist_ok=False)
    write_csv(out / "reference_D1.csv", base_rows)
    write_csv(out / "distinct_D34_parameters.csv", variant_rows)
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(counts, indent=2))


if __name__ == "__main__":
    main()
