#!/usr/bin/env python3
"""Consolidate the best finite-search (t0,y0) candidate per character and D.

The result is a screening table, not a proof.  A candidate still needs the
D-specific region-(a) GP/Arb and region-(b)/(c) Arb checks.
"""

from __future__ import annotations

import csv
import json
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "output"
DS = (("3/4", Fraction(3, 4)), ("5/6", Fraction(5, 6)), ("1", Fraction(1)))


def read_csv(path: Path) -> list[dict[str, str]]:
    if not path.exists():
        return []
    with path.open(newline="", encoding="utf-8") as f:
        return [dict(r) for r in csv.DictReader(f)]


def lam_of(row: dict[str, str]) -> Fraction | None:
    # Recompute the objective from the parameters. Some menu-screen CSVs were
    # produced in binary floating point and stored values such as
    # 0.28500000000000003 for the exact decimal pair (0.28, 0.10).
    if row.get("t0") and row.get("y0"):
        try:
            t, y = Fraction(row["t0"]), Fraction(row["y0"])
            return t + y * y / 2
        except (ValueError, ZeroDivisionError):
            pass
    raw = row.get("lambda") or row.get("lambda_L") or row.get("lambda_screen")
    if not raw:
        return None
    try:
        return Fraction(raw)
    except (ValueError, ZeroDivisionError):
        return Fraction(float(raw)).limit_denominator(10**9)


def candidate_sources(D: str) -> list[tuple[Path, str]]:
    # The original all-conductor menu is the D=1 baseline and the seed file
    # for the D<1 local searches; it is not itself a D<1 verification.
    out: list[tuple[Path, str]] = []
    if D == "1":
        out.append((OUT / "lambda_candidates_all.csv", "21-pair menu"))
        out.append((OUT / "refine_m399768_D1_test_D_1.csv", "targeted local mesh"))
        out.append((OUT / "refine_dense_D1_D_1.csv", "dense-seed local refinement"))
    else:
        tag = D.replace("/", "_")
        out.append((OUT / f"best_pairs_by_D_local_mesh_D_{tag}.csv", "all-conductor local mesh"))
        out.append((OUT / f"best_pairs_by_D_refined_upto20k_D_{tag}.csv", "iterative local refinement"))
        if D == "5/6":
            out.append((OUT / "refine_dense_D5_6_D_5_6.csv", "targeted dense-seed local refinement"))
        if D == "3/4":
            out.extend([
                (OUT / "refine_m19740_D3_test_D_3_4.csv", "targeted dense-seed refinement"),
                (OUT / "refine_m19860_D3_test_D_3_4.csv", "targeted dense-seed refinement"),
            ])
    # A finer, D-specific scan of the small conductors m=3,...,8 was run
    # separately. Keep both outputs in the comparison: the P=5 pass improves
    # the recorded m=5,D=1 and m=7 candidates.
    out.extend([
        (OUT / "test_best_pairs_m3_8.csv", "fine local mesh for m=3..8"),
        (OUT / "test_best_pairs_m3_8_P.csv", "fine local mesh for m=3..8, P=5"),
    ])
    # The low-conductor all-D run can improve D=1 as well.
    if D == "1":
        out.append((OUT / "best_pairs_by_D_refined_upto20k_D_1.csv", "dense-seed local refinement"))
    return out


def main() -> None:
    xrows = read_csv(OUT / "X_candidates_all.csv")
    indexed: dict[tuple[str, int, int], list[tuple[Fraction, dict[str, str], str, str]]] = {}
    for D, Dfrac in DS:
        for path, method in candidate_sources(D):
            for row in read_csv(path):
                if row.get("D") and row["D"] != D:
                    continue
                try:
                    m, d = int(row.get("m", -1)), int(row.get("d", 0))
                    lam = lam_of(row)
                    if lam is None or not row.get("t0") or not row.get("y0"):
                        continue
                    if not (0 < lam < Dfrac * Dfrac / 2
                            and 0 < Fraction(row["y0"]) < Dfrac):
                        continue
                except (ValueError, ZeroDivisionError):
                    continue
                indexed.setdefault((D, m, d), []).append((lam, row, method, path.name))
    out_csv = OUT / "best_pairs_by_m_and_D_candidates.csv"
    out_csv.parent.mkdir(parents=True, exist_ok=True)
    fields = ["m", "d", "parity_a", "D", "t0", "y0", "lambda",
              "search_method", "first_block_M_range", "bottom_margin_float",
              "top_margin_D_float", "tail_M1", "tail_margin_float", "status"]
    summary: dict[str, object] = {
        "character_rows": len(xrows), "table_rows": 0, "D": {},
        "selection_rule": "minimum exact t0+y0^2/2 among the listed finite-screen sources for each (m,d,D)",
        "screening_scope": "floating-point first region-(b) block, D upper edge, and analytic region-(c) tail; region (a) and all finite region-(b) blocks still require GP/Arb",
        "frontier_interpretation": "largest conductor with a surviving recorded candidate, not a proven maximal feasible conductor",
        "candidate_sources": {
            D: [{"file": str(path.name), "method": method}
                for path, method in candidate_sources(D)]
            for D, _ in DS
        },
    }
    tallies = {D: {"count": 0, "conductors": set(), "largest": None,
                   "largest_rows": [], "smallest_lambda": None}
               for D, _ in DS}
    with out_csv.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=fields)
        writer.writeheader()
        for x in xrows:
            m, d = int(x["m"]), int(x["d"])
            for D, _ in DS:
                choices = indexed.get((D, m, d), [])
                if choices:
                    lam, row, method, source_file = min(choices, key=lambda z: z[0])
                    t_exact, y_exact = Fraction(row["t0"]), Fraction(row["y0"])
                    mlo = row.get("first_block_Mlo", "")
                    mhi = row.get("first_block_Mhi", "")
                    m_range = f"{mlo}:{mhi}" if mlo and mhi else row.get("initial_b_block_M", "")
                    rec = {"m": str(m), "d": str(d), "parity_a": str(0 if d > 0 else 1),
                           "D": D,
                           "t0": str(t_exact), "y0": str(y_exact), "lambda": str(lam),
                           "search_method": method,
                           "first_block_M_range": m_range,
                           "bottom_margin_float": row.get("first_block_bottom_margin", row.get("initial_b_bottom_margin_float", "")),
                           "top_margin_D_float": row.get("first_block_top_margin_D", row.get("initial_b_top_margin_float", "")),
                           "tail_M1": row.get("tail_M1", row.get("c_tail_M1_candidate", "")),
                           "tail_margin_float": row.get("tail_margin", row.get("c_tail_margin_float", "")),
                           "status": "floating_screen_only"}
                    tally = tallies[D]
                    tally["count"] += 1
                    tally["conductors"].add(m)
                    if tally["smallest_lambda"] is None or lam < tally["smallest_lambda"]:
                        tally["smallest_lambda"] = lam
                    if tally["largest"] is None or m > tally["largest"]:
                        tally["largest"], tally["largest_rows"] = m, []
                    if m == tally["largest"]:
                        tally["largest_rows"].append({k: rec[k] for k in ("m", "d", "t0", "y0", "lambda")})
                else:
                    rec = {"m": str(m), "d": str(d), "parity_a": str(0 if d > 0 else 1),
                           "D": D, "t0": "", "y0": "", "lambda": "",
                           "search_method": "", "first_block_M_range": "",
                           "bottom_margin_float": "", "top_margin_D_float": "",
                           "tail_M1": "", "tail_margin_float": "",
                           "status": "no_screened_pair"}
                writer.writerow(rec)
                summary["table_rows"] += 1

    # Also provide the requested one-row-per-conductor-and-D view. If a
    # conductor has two primitive real characters, retain the discriminant
    # that gives the smaller screened objective in a separate selected_d
    # column; the full character-level table above remains authoritative.
    best_by_conductor: dict[tuple[int, str], dict[str, str]] = {}
    with out_csv.open(newline="", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            if row["status"] != "floating_screen_only":
                continue
            key = (int(row["m"]), row["D"])
            old = best_by_conductor.get(key)
            if old is None or Fraction(row["lambda"]) < Fraction(old["lambda"]):
                best_by_conductor[key] = row
    conductor_csv = OUT / "best_pair_per_conductor_and_D.csv"
    conductor_fields = ["m", "D", "available_real_characters", "selected_d",
                        "parity_a", "t0", "y0", "lambda", "search_method",
                        "first_block_M_range", "bottom_margin_float",
                        "top_margin_D_float", "tail_M1", "tail_margin_float", "status"]
    characters_by_conductor: dict[int, int] = {}
    for x in xrows:
        m = int(x["m"])
        characters_by_conductor[m] = characters_by_conductor.get(m, 0) + 1
    with conductor_csv.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=conductor_fields)
        writer.writeheader()
        for m in sorted(characters_by_conductor):
            for D, _ in DS:
                row = best_by_conductor.get((m, D))
                if row:
                    rec = {"m": str(m), "D": D,
                           "available_real_characters": str(characters_by_conductor[m]),
                           "selected_d": row["d"], "parity_a": row["parity_a"],
                           "t0": row["t0"], "y0": row["y0"], "lambda": row["lambda"],
                           "search_method": row["search_method"],
                           "first_block_M_range": row["first_block_M_range"],
                           "bottom_margin_float": row["bottom_margin_float"],
                           "top_margin_D_float": row["top_margin_D_float"],
                           "tail_M1": row["tail_M1"],
                           "tail_margin_float": row["tail_margin_float"],
                           "status": "floating_screen_only"}
                else:
                    rec = {"m": str(m), "D": D,
                           "available_real_characters": str(characters_by_conductor[m]),
                           "selected_d": "", "parity_a": "", "t0": "", "y0": "",
                           "lambda": "", "search_method": "",
                           "first_block_M_range": "", "bottom_margin_float": "",
                           "top_margin_D_float": "", "tail_M1": "",
                           "tail_margin_float": "", "status": "no_screened_pair"}
                writer.writerow(rec)
    summary["conductor_table_rows"] = 3 * len(characters_by_conductor)
    summary["conductor_table_path"] = str(conductor_csv)
    for D, _ in DS:
        tally = tallies[D]
        summary["D"][D] = {
            "candidate_character_rows": tally["count"],
            "candidate_conductors": len(tally["conductors"]),
            "largest_conductor_with_candidate": tally["largest"],
            "smallest_lambda_found": str(tally["smallest_lambda"]) if tally["smallest_lambda"] is not None else None,
            "largest_conductor_rows": tally["largest_rows"],
            "scope": "finite floating-point screening only; not a global optimum or proof",
        }
    out_json = OUT / "best_pairs_by_m_and_D_candidates_summary.json"
    out_json.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_csv} ({summary['table_rows']} rows)")
    print(json.dumps(summary["D"], indent=2))


if __name__ == "__main__":
    main()
