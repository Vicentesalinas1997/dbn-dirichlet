#!/usr/bin/env python3
"""Consolidate exact, fully verified parameter pairs for 3 <= m <= 97."""

from __future__ import annotations

import csv
from fractions import Fraction
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "codigosfinales2" / "output"
SEARCH = OUT / "m3_97_search"
LONG_CSV = SEARCH / "pairs_m3_97_by_character_and_D.csv"
WIDE_CSV = SEARCH / "best_pairs_m3_97_wide.csv"
SUMMARY_JSON = SEARCH / "pairs_m3_97_by_character_and_D_summary.json"
HIGH_SUMMARY = OUT / "m3_97_full_certificates_parallel" / "batch_summary.json"
M34_SUMMARY = OUT / "m3_m4_stronger_pair_audit" / "summary.json"
M13_CERT = OUT / "m3_97_full_certificates" / "m13_d13_refined_P10" / "arb_certification_m13_d13" / "certificate_m13_d13_all.json"
RETUNED_SUMMARY = OUT / "retuned_D_certificates" / "retuned_D_certificate_summary.json"
SPECIFIC_SUMMARY = OUT / "d_specific_improvement_certificates" / "certified_improvement_summary.json"
FINAL = OUT / "m3_97_final_certificates"
D_VALUES = ("3/4", "5/6", "1")
CAPS = {D: Fraction(D) ** 2 / 2 for D in D_VALUES}


def load_json(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def report_metrics(path: Path) -> tuple[str, str, str]:
    data = load_json(path)
    region_a = data.get("region_a", {})
    bc = data.get("region_b_c", {})
    b = bc.get("region_b", {})
    c = bc.get("region_c", {})
    return (
        str(region_a.get("minimum_moving_time_interval_margin_lower", "")),
        str(b.get("minimum_bottom_edge_clearance_lower", "")),
        str(c.get("claim_c_clearance_lower", "")),
    )


def add_record(records: dict, *, m: int, d: int, t0: str, y0: str,
               certificate_source: str, origin: str,
               margins: tuple[str, str, str] = ("", "", "")) -> None:
    t, y = Fraction(t0), Fraction(y0)
    lam = t + y * y / 2
    records[(m, d)] = {
        "m": m, "d": d, "t0": str(t), "y0": str(y), "lambda": str(lam),
        "certificate_source": certificate_source, "origin": origin,
        "region_a_min_moving_margin": margins[0],
        "region_b_min_bottom_clearance": margins[1],
        "region_c_clearance": margins[2],
    }


def write_csv(path: Path, rows: list[dict], fields: list[str]) -> None:
    with path.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields)
        writer.writeheader()
        writer.writerows(rows)


def main() -> None:
    rows = list(csv.DictReader(LONG_CSV.open(newline="", encoding="utf-8")))
    by_char_D = {(int(r["m"]), int(r["d"]), r["D"]): r for r in rows}
    chars = sorted({(int(r["m"]), int(r["d"])) for r in rows})
    records: dict[tuple[int, int], dict] = {}

    # Existing D=1 full reports from the m=11..39 batch and the already
    # validated m=8, d=-8 case. We replace early rows below where a newer
    # authoritative certificate has a different pair.
    for (m, d), row in sorted({(int(r["m"]), int(r["d"])): r for r in rows if r["D"] == "1"}.items()):
        if row["certificate_status"] != "fully certified":
            continue
        source = Path(row["certificate_source"])
        if not source.is_absolute():
            source = OUT / source
        if source.is_file():
            data = load_json(source)
            if data.get("status") == "passed" and str(data.get("t0")) == row["certified_t0"] and str(data.get("y0")) == row["certified_y0"]:
                add_record(records, m=m, d=d, t0=row["certified_t0"], y0=row["certified_y0"],
                           certificate_source=str(source), origin="existing full Arb certificate",
                           margins=report_metrics(source))

    # Exact m=3 and m=4 candidates were re-run through GP and Arb (a)-(c).
    m34 = load_json(M34_SUMMARY)
    for case in m34["cases"]:
        if case["status"] != "passed_all_regions":
            raise RuntimeError(f"m={case['m']} candidate did not pass all regions")
        cert = Path(case["certificate"])
        margins = (str(case["region_a_min_margin"]),
                   str(case["region_b_min_bottom_clearance"]),
                   str(case["region_c_clearance"]))
        add_record(records, m=int(case["m"]), d=int(case["d"]),
                   t0=case["t0"], y0=case["y0"], certificate_source=str(cert),
                   origin="fresh GP and Arb verification of the stronger pair", margins=margins)

    # The certified retuning and conductor-7 refinement summaries contain
    # complete Arb proofs; their region (a) certificates are inherited from
    # a larger verified box, which contains the target domains.
    retuned = load_json(RETUNED_SUMMARY)
    for case in retuned["cases"]:
        if not str(case.get("status", "")).startswith("passed"):
            continue
        m, d = int(case["m"]), int(case["d"])
        if (m, d) == (3, -3):
            # Use the newer, stronger candidate fully certified above.
            continue
        if (m, d) == (4, -4):
            continue
        if (m, d) == (7, -7):
            # Use the separately verified lower-lambda refinement below.
            continue
        if (m, d) == (8, -8):
            # The full standalone report below has the smaller lambda.
            continue
        a = case.get("region_a_inherited_parent_certificate", {})
        b = case.get("region_b", {})
        c = case.get("region_c", {})
        margins = (str(a.get("parent_min_interval_margin", "")),
                   str(b.get("minimum_bottom_edge_clearance_lower", "")),
                   str(c.get("claim_c_clearance_lower", "")))
        add_record(records, m=m, d=d, t0=case["t0_exact"], y0=case["y0_exact"],
                   certificate_source=str(RETUNED_SUMMARY), origin="retuned full Arb summary", margins=margins)

    specific = load_json(SPECIFIC_SUMMARY)
    for case in specific["cases"]:
        if case.get("status") != "passed":
            continue
        m, d = int(case["m"]), int(case["d"])
        if (m, d) == (3, -3):
            # The newly rerun m=3 pair is stronger and fully certified.
            continue
        a = case.get("region_a", {})
        b = case.get("regions_b_c", {})
        margins = (str(a.get("minimum_parent_moving_time_margin", "")),
                   str(b.get("minimum_bottom_edge_clearance_lower", "")),
                   str(b.get("region_c_clearance_lower", "")))
        add_record(records, m=m, d=d, t0=case["t0_exact"], y0=case["y0_exact"],
                   certificate_source=str(SPECIFIC_SUMMARY), origin="full Arb local refinement", margins=margins)

    # The strongest verified m=8 negative-discriminant pair has a standalone
    # all-regions certificate.
    m8minus = OUT / "m8_new_pair_D1_d-8" / "arb_certification_m8_d-8" / "certificate_m8_d-8_all.json"
    m8data = load_json(m8minus)
    if m8data.get("status") != "passed":
        raise RuntimeError("m=8, d=-8 all-regions certificate is not passed")
    add_record(records, m=8, d=-8, t0=str(m8data["t0"]), y0=str(m8data["y0"]),
               certificate_source=str(m8minus), origin="standalone all-regions Arb certificate",
               margins=report_metrics(m8minus))

    # m=13: the first screened pair failed (b)/(c); this is the refined pair
    # whose complete Arb report passed.
    m13 = load_json(M13_CERT)
    if m13.get("status") != "passed":
        raise RuntimeError("m=13 refined all-regions certificate is not passed")
    add_record(records, m=13, d=13, t0=str(m13["t0"]), y0=str(m13["y0"]),
               certificate_source=str(M13_CERT), origin="refined all-regions Arb certificate",
               margins=(str(m13.get("region_a", {}).get("minimum_moving_time_interval_margin_lower", "")),
                        str(m13.get("region_b_c", {}).get("region_b", {}).get("minimum_bottom_edge_clearance_lower", "")),
                        str(m13.get("region_b_c", {}).get("region_c", {}).get("claim_c_clearance_lower", ""))))

    # The 37 conductors >=40 were fully certified by the completed batch.
    high = load_json(HIGH_SUMMARY)
    if high.get("status") != "completed" or len(high.get("cases", [])) != 37:
        raise RuntimeError("The m>=40 batch is not complete")
    for case in high["cases"]:
        if case.get("status") != "passed_all_regions":
            raise RuntimeError(f"Unpassed high-conductor case: {case}")
        add_record(records, m=int(case["m"]), d=int(case["d"]),
                   t0=case["t0"], y0=case["y0"],
                   certificate_source=str(case["certificate"]),
                   origin="completed m=40..97 GP and Arb batch",
                   margins=(str(case.get("region_a_min_margin", "")),
                            str(case.get("region_b_min_bottom_clearance", "")),
                            str(case.get("region_c_clearance", ""))))

    if set(records) != set(chars):
        missing = sorted(set(chars) - set(records))
        extra = sorted(set(records) - set(chars))
        raise RuntimeError(f"Character coverage mismatch; missing={missing}, extra={extra}")

    # Verify the exact identity lambda=t0+y0^2/2 and build one row per
    # primitive real character and each D. A D=1 certificate is an enclosing
    # proof for the smaller D domains; strict comparison decides improvement.
    master_rows: list[dict] = []
    char_rows: list[dict] = []
    for m, d in chars:
        rec = records[(m, d)]
        t, y, lam = Fraction(rec["t0"]), Fraction(rec["y0"]), Fraction(rec["lambda"])
        if t + y * y / 2 != lam or not (0 < y < 1) or not (0 <= t <= Fraction(1, 2)):
            raise RuntimeError(f"Invalid exact pair for {(m, d)}: {rec}")
        base = {"m": m, "d": d, "parity_a": int(by_char_D[(m, d, "1")]["parity_a"]),
                "t0": str(t), "y0": str(y), "lambda": str(lam),
                "lambda_decimal": f"{float(lam):.12g}",
                "certificate_source": rec["certificate_source"], "certificate_origin": rec["origin"],
                "region_a_min_moving_margin_lower": rec["region_a_min_moving_margin"],
                "region_b_min_bottom_clearance_lower": rec["region_b_min_bottom_clearance"],
                "region_c_clearance_lower": rec["region_c_clearance"]}
        char_row = dict(base)
        for D in D_VALUES:
            gap = Fraction(D) ** 2 - y * y - 2 * t
            diff = CAPS[D] - lam
            screen = by_char_D[(m, d, D)]
            improves = diff > 0
            status = ("fully certified; strict improvement" if improves else
                      "full zero-free pair certified; trivial D^2/2 bound is sharper")
            master_rows.append({
                **base, "D": D, "trivial_bound_D_squared_over_2": str(CAPS[D]),
                "gap_D_squared_minus_y0_squared_minus_2t0": str(gap),
                "improvement_over_trivial": str(diff) if improves else "",
                "strict_improvement": str(improves).lower(), "status_for_D": status,
                "screen_candidate_found_for_D": str(bool(screen["screen_candidate_t0"])).lower(),
                "screen_candidate_t0": screen["screen_candidate_t0"],
                "screen_candidate_y0": screen["screen_candidate_y0"],
                "screen_candidate_lambda": screen["screen_lambda"],
            })
            prefix = {"3/4": "d34", "5/6": "d56", "1": "d1"}[D]
            char_row[f"{prefix}_trivial_bound"] = str(CAPS[D])
            char_row[f"{prefix}_strict_improvement"] = str(improves).lower()
            char_row[f"{prefix}_improvement_gap"] = str(diff) if improves else ""
            char_row[f"{prefix}_status"] = status
        char_rows.append(char_row)

    FINAL.mkdir(parents=True, exist_ok=True)
    long_fields = list(master_rows[0])
    char_fields = list(char_rows[0])
    write_csv(FINAL / "certified_pairs_by_character_and_D.csv", master_rows, long_fields)
    write_csv(FINAL / "certified_pairs_by_character.csv", char_rows, char_fields)

    # Update the original working table only for D rows where the exact pair
    # is a strict improvement over D^2/2. Raw screen columns are preserved.
    for row in rows:
        m, d, D = int(row["m"]), int(row["d"]), row["D"]
        rec = records[(m, d)]
        t, y, lam = Fraction(rec["t0"]), Fraction(rec["y0"]), Fraction(rec["lambda"])
        gap = Fraction(D) ** 2 - y * y - 2 * t
        if gap > 0:
            row["certified_t0"] = str(t)
            row["certified_y0"] = str(y)
            row["certified_lambda"] = str(lam)
            row["certified_admissibility_gap_D2_minus_y02_minus_2t0"] = str(gap)
            row["certificate_scope"] = "full D=1 enclosing-domain verification of regions (a)-(c); exact strict D gap checked"
            row["certificate_source"] = rec["certificate_source"]
            row["certificate_status"] = "fully certified"
            row["recommended_t0"] = str(t)
            row["recommended_y0"] = str(y)
            row["recommended_lambda"] = str(lam)
            row["recommended_status"] = "certified strict improvement over D^2/2"
        else:
            row["certified_t0"] = ""
            row["certified_y0"] = ""
            row["certified_lambda"] = ""
            row["certified_admissibility_gap_D2_minus_y02_minus_2t0"] = str(gap)
            row["certificate_scope"] = "D=1 zero-free pair is certified, but it does not improve the D^2/2 bound"
            row["certificate_source"] = rec["certificate_source"]
            row["certificate_status"] = ""
            row["recommended_t0"] = ""
            row["recommended_y0"] = ""
            row["recommended_lambda"] = ""
            row["recommended_status"] = "use trivial D^2/2 bound; no strict improvement from this pair"
    write_csv(LONG_CSV, rows, list(rows[0]))

    # Refresh compact working summary from the now-correct strict-D statuses.
    by_char: dict[tuple[str, str], dict[str, dict]] = {}
    for row in rows:
        by_char.setdefault((row["m"], row["d"]), {})[row["D"]] = row
    wide_fields = ["m", "d", "parity_a"]
    for D, prefix in (("3/4", "d34"), ("5/6", "d56"), ("1", "d1")):
        wide_fields += [f"{prefix}_t0", f"{prefix}_y0", f"{prefix}_lambda", f"{prefix}_status"]
    wide_rows = []
    for (m, d), by_D in sorted(by_char.items(), key=lambda x: (int(x[0][0]), int(x[0][1]))):
        out = {"m": m, "d": d, "parity_a": by_D["1"]["parity_a"]}
        for D, prefix in (("3/4", "d34"), ("5/6", "d56"), ("1", "d1")):
            row = by_D[D]
            out[f"{prefix}_t0"] = row["recommended_t0"]
            out[f"{prefix}_y0"] = row["recommended_y0"]
            out[f"{prefix}_lambda"] = row["recommended_lambda"]
            out[f"{prefix}_status"] = row["recommended_status"]
        wide_rows.append(out)
    write_csv(WIDE_CSV, wide_rows, wide_fields)

    completed = {D: [] for D in D_VALUES}
    for row in rows:
        if row["certificate_status"] == "fully certified":
            completed[row["D"]].append({"m": int(row["m"]), "d": int(row["d"]),
                                         "t0": row["certified_t0"], "y0": row["certified_y0"],
                                         "lambda": row["certified_lambda"],
                                         "certificate_source": row["certificate_source"]})
    prior = load_json(SUMMARY_JSON)
    prior["complete_certificates"] = completed
    prior["final_audit"] = {
        "characters": len(chars), "verified_pairs": len(records),
        "D_strict_improvement_counts": {D: len(completed[D]) for D in D_VALUES},
        "m3_m4_stronger_pairs_recertified": True,
        "m13_refined_pair_used": True,
        "warning": "The local parameter search is exploratory and does not establish global optimality. Each listed pair is fully verified for its zero-free regions."
    }
    SUMMARY_JSON.write_text(json.dumps(prior, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    # Machine-readable final overview and a short provenance note.
    overview = {
        "range": "3<=m<=97", "primitive_real_characters": len(chars),
        "verified_pairs": len(records), "D_values": list(D_VALUES),
        "D_strict_improvement_counts": {D: len(completed[D]) for D in D_VALUES},
        "all_regions_passed_for_every_character": True,
        "verification": "PARI/GP region-(a) contour checks plus Arb interval checks for region (a), the complete left edge, and regions (b)/(c); smaller-D applicability uses exact rational gaps.",
        "search_limit": "Candidates came from finite local meshes seeded by P=5/P=10 truncated Euler-product screens; these are best verified pairs found, not proven global optima.",
        "notes": [
            "The full D=1 zero-free domains enclose the smaller-D domains.",
            "A D-specific improvement is counted only when lambda < D^2/2, checked exactly.",
            "For D=3/4, rows without strict improvement retain the trivial D^2/2 bound.",
            "For m=13, the first screened candidate was replaced by the refined pair 11/40, 4/25 after a full certificate."
        ],
        "files": {
            "by_character": "certified_pairs_by_character.csv",
            "by_character_and_D": "certified_pairs_by_character_and_D.csv",
        }
    }
    (FINAL / "summary.json").write_text(json.dumps(overview, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    readme = """# Certificados para caracteres reales primitivos, 3 <= m <= 97\n\n"""
    readme += f"Se consolidaron {len(chars)} caracteres reales primitivos. Cada par listado tiene verificación completa de las regiones (a), (b) y (c). Recuentos de mejoras estrictas: D=3/4: {len(completed['3/4'])}; D=5/6: {len(completed['5/6'])}; D=1: {len(completed['1'])}.\n\n"
    readme += "La búsqueda de parámetros usa mallas locales y productos de Euler truncados; los pares son los mejores encontrados en esa búsqueda, no una prueba de optimalidad global. Los certificados D=1 cubren por inclusión los dominios de D menores, y la condición lambda < D^2/2 se verifica con fracciones exactas. Cuando no hay mejora estricta para D=3/4, se conserva la cota trivial 9/32.\n\n"
    readme += "El archivo `certified_pairs_by_character_and_D.csv` tiene una fila por carácter y D; `certified_pairs_by_character.csv` tiene una fila por carácter y los tres estados D.\n"
    (FINAL / "README_es.md").write_text(readme, encoding="utf-8")

    print(json.dumps({"characters": len(chars), "pairs": len(records),
                      "strict_improvements": {D: len(completed[D]) for D in D_VALUES},
                      "final_dir": str(FINAL)}, indent=2))


if __name__ == "__main__":
    main()
