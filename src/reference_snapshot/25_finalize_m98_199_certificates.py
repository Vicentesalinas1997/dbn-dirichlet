#!/usr/bin/env python3
"""Consolidate certified parameter pairs for real primitive characters 98<m<200."""

from __future__ import annotations

import csv
from fractions import Fraction
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
OUT = ROOT / "output"
CERT_DIR = OUT / "m98_199_full_certificates"
SUMMARY = CERT_DIR / "batch_summary.json"
SEARCH_FILES = {
    "3/4": OUT / "m98_199_local_refine_D_3_4.csv",
    "5/6": OUT / "m98_199_local_refine_D_5_6.csv",
    "1": OUT / "m98_199_local_refine_D_1.csv",
}
FINAL = OUT / "m98_199_final_certificates"
D_VALUES = ("3/4", "5/6", "1")


def read_json(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def write_csv(path: Path, rows: list[dict], fields: list[str]) -> None:
    with path.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields)
        writer.writeheader()
        writer.writerows(rows)


def main() -> None:
    batch = read_json(SUMMARY)
    cases = batch.get("cases", [])
    if batch.get("status") != "completed" or len(cases) != 61:
        raise RuntimeError(f"Expected 61 completed certificates, got status={batch.get('status')} n={len(cases)}")
    if any(c.get("status") != "passed_all_regions" for c in cases):
        raise RuntimeError("At least one character did not pass all three regions")

    by_char = {(int(c["m"]), int(c["d"])): c for c in cases}
    if len(by_char) != 61:
        raise RuntimeError("Duplicate or missing character key in certification summary")

    searches: dict[str, dict[tuple[int, int], dict]] = {}
    for D, path in SEARCH_FILES.items():
        rows = list(csv.DictReader(path.open(newline="", encoding="utf-8")))
        searches[D] = {(int(r["m"]), int(r["d"])): r for r in rows}
        if set(searches[D]) != set(by_char):
            raise RuntimeError(f"Character coverage mismatch in D={D} search file")

    detail_rows: list[dict] = []
    wide_rows: list[dict] = []
    strict_by_D = {D: 0 for D in D_VALUES}
    no_candidate_by_D = {D: 0 for D in D_VALUES}
    for (m, d), cert in sorted(by_char.items()):
        t, y = Fraction(cert["t0"]), Fraction(cert["y0"])
        lam = t + y * y / 2
        if str(lam) != cert["lambda"]:
            raise RuntimeError(f"Incorrect lambda in certificate row {(m, d)}")
        parity = int(cert.get("parity_a", "-1")) if "parity_a" in cert else None
        if parity is None:
            # The parity is also present in all three local-search files.
            parity = int(searches["1"][(m, d)]["parity_a"])

        cert_path = Path(cert["certificate"])
        if not cert_path.is_file():
            raise RuntimeError(f"Missing all-regions certificate: {cert_path}")

        row_wide = {"m": m, "d": d, "parity_a": parity}
        for D in D_VALUES:
            cap = Fraction(D) ** 2 / 2
            gap = Fraction(D) ** 2 - y * y - 2 * t
            screen = searches[D][(m, d)]
            found = bool(screen.get("t0")) and bool(screen.get("y0"))
            if found:
                # The candidate search found this same pair for each D where
                # it reports a candidate; the full D=1 certificate encloses
                # the smaller-D regions as well.
                if screen["t0"] != str(t) or screen["y0"] != str(y):
                    raise RuntimeError(f"D={D} screen pair differs from certified pair at {(m, d)}")
            else:
                no_candidate_by_D[D] += 1

            improves = gap > 0
            if improves:
                strict_by_D[D] += 1
                bound = lam
                bound_kind = "certified pair"
                bound_status = "fully certified strict improvement"
                used_t, used_y = str(t), str(y)
            else:
                bound = cap
                bound_kind = "trivial D^2/2"
                bound_status = "trivial bound; selected pair does not improve it"
                used_t, used_y = "", ""

            detail_rows.append({
                "m": m,
                "d": d,
                "parity_a": parity,
                "D": D,
                "screen_candidate_found": str(found).lower(),
                "screen_candidate_t0": screen.get("t0", ""),
                "screen_candidate_y0": screen.get("y0", ""),
                "screen_candidate_lambda": screen.get("lambda", ""),
                "certified_pair_t0": str(t),
                "certified_pair_y0": str(y),
                "certified_pair_lambda": str(lam),
                "D_squared_over_2": str(cap),
                "exact_admissibility_gap_D2_minus_y02_minus_2t0": str(gap),
                "strict_improvement": str(improves).lower(),
                "bound_used": str(bound),
                "bound_type": bound_kind,
                "bound_status": bound_status,
                "region_a_minimum_moving_margin": cert.get("region_a_margin", ""),
                "region_b_minimum_bottom_clearance": cert.get("region_b_bottom_clearance", ""),
                "region_c_clearance": cert.get("region_c_clearance", ""),
                "all_regions_certificate": str(cert_path),
            })

            pfx = {"3/4": "d34", "5/6": "d56", "1": "d1"}[D]
            row_wide[f"{pfx}_t0"] = used_t
            row_wide[f"{pfx}_y0"] = used_y
            row_wide[f"{pfx}_lambda_bound"] = str(bound)
            row_wide[f"{pfx}_bound_type"] = bound_kind
            row_wide[f"{pfx}_strict_improvement"] = str(improves).lower()
        row_wide.update({
            "D1_certified_pair_t0": str(t),
            "D1_certified_pair_y0": str(y),
            "D1_certified_pair_lambda": str(lam),
            "all_regions_certificate": str(cert_path),
        })
        wide_rows.append(row_wide)

    FINAL.mkdir(parents=True, exist_ok=True)
    write_csv(FINAL / "certified_pairs_by_character_and_D.csv", detail_rows, list(detail_rows[0]))
    write_csv(FINAL / "certified_pairs_by_character.csv", wide_rows, list(wide_rows[0]))

    per_D = {}
    for D in D_VALUES:
        cap = Fraction(D) ** 2 / 2
        improved = [r for r in detail_rows if r["D"] == D and r["strict_improvement"] == "true"]
        per_D[D] = {
            "trivial_bound": str(cap),
            "characters_with_strict_pair_bound": len(improved),
            "characters_using_trivial_bound": 61 - len(improved),
            "characters_without_local_screen_candidate": no_candidate_by_D[D],
            "largest_certified_lambda_among_strict_improvements": max((Fraction(r["certified_pair_lambda"]) for r in improved), default=None).__str__(),
            "smallest_certified_lambda_among_strict_improvements": min((Fraction(r["certified_pair_lambda"]) for r in improved), default=None).__str__(),
        }

    overview = {
        "range": "98 < m < 200",
        "distinct_conductors": sorted({m for m, _ in by_char}),
        "primitive_real_characters": len(by_char),
        "all_characters_passed_regions_a_b_c": True,
        "D_results": per_D,
        "verification": "The selected pair for each character was checked in regions (a), (b), and (c): PARI/GP moving-boundary check for region (a), followed by Arb interval certificates for region (a), the left edge, and regions (b)/(c). Each D=1 certified domain encloses the corresponding smaller-D domain; strict D admissibility was checked with exact rational arithmetic.",
        "search_limit": "The parameter pairs are candidates from finite local searches, not proofs of global optimality. When the pair does not yield a strict improvement for D, the table uses the trivial D^2/2 bound.",
        "files": {
            "by_character": "certified_pairs_by_character.csv",
            "by_character_and_D": "certified_pairs_by_character_and_D.csv",
        },
    }
    (FINAL / "summary.json").write_text(json.dumps(overview, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    lines = [
        "# Certified parameter bounds for real primitive characters, 98 < m < 200",
        "",
        "The completed batch contains 61 real primitive characters across 55 conductors. Every selected pair passed the checks for regions (a), (b), and (c). Characters with discriminants `d=m` and `d=-m` are listed separately.",
        "",
        "The finite local search produced the following strict-improvement counts:",
        "",
        "| D | Trivial bound D²/2 | Strict pair bounds | Trivial bound retained | No local candidate |",
        "|---:|---:|---:|---:|---:|",
    ]
    for D in D_VALUES:
        r = per_D[D]
        lines.append(f"| {D} | {r['trivial_bound']} | {r['characters_with_strict_pair_bound']} | {r['characters_using_trivial_bound']} | {r['characters_without_local_screen_candidate']} |")
    lines += [
        "",
        "The pairs are the best candidates found by the finite search; the search does not establish global optimality. The D=1 certificates cover the smaller-D regions by inclusion, and the exact admissibility gap is recorded in the detailed CSV. When a pair does not improve the bound, the table retains D²/2.",
        "",
        "`certified_pairs_by_character_and_D.csv` has one row per character and D. `certified_pairs_by_character.csv` has one row per character with the three resulting bounds.",
    ]
    (FINAL / "README_es.md").write_text("\n".join(lines) + "\n", encoding="utf-8")

    print(json.dumps({
        "characters": len(by_char),
        "conductors": len({m for m, _ in by_char}),
        "all_certificates_passed": True,
        "D_results": per_D,
        "output_dir": str(FINAL),
    }, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
