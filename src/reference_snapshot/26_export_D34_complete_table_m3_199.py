#!/usr/bin/env python3
"""Export the complete D=3/4 table for 3<=m<=199 from certified summaries."""

from __future__ import annotations

import csv
import math
from pathlib import Path


ROOT = Path(__file__).resolve().parent
OUT = ROOT / "output"
INPUTS = (
    OUT / "m3_97_final_certificates" / "certified_pairs_by_character_and_D.csv",
    OUT / "m98_199_final_certificates" / "certified_pairs_by_character_and_D.csv",
)
CSV_OUT = OUT / "D34_complete_table_m3_199.csv"
MD_OUT = OUT / "D34_complete_table_m3_199.md"


def prime(n: int) -> bool:
    return n >= 2 and all(n % k for k in range(2, math.isqrt(n) + 1))


def main() -> None:
    rows: list[dict[str, str]] = []
    for path in INPUTS:
        with path.open(newline="", encoding="utf-8") as stream:
            for src in csv.DictReader(stream):
                if src["D"] != "3/4":
                    continue
                m, d = int(src["m"]), int(src["d"])
                old_format = "screen_candidate_found_for_D" in src
                found = (src["screen_candidate_found_for_D"] if old_format
                         else src["screen_candidate_found"])
                if old_format:
                    cand_t, cand_y, cand_lam = (src["screen_candidate_t0"],
                                                src["screen_candidate_y0"],
                                                src["screen_candidate_lambda"])
                    pair_t, pair_y, pair_lam = src["t0"], src["y0"], src["lambda"]
                    bound = src["trivial_bound_D_squared_over_2"] if src["strict_improvement"] != "true" else src["lambda"]
                else:
                    cand_t, cand_y, cand_lam = (src["screen_candidate_t0"],
                                                src["screen_candidate_y0"],
                                                src["screen_candidate_lambda"])
                    pair_t, pair_y, pair_lam = (src["certified_pair_t0"],
                                                src["certified_pair_y0"],
                                                src["certified_pair_lambda"])
                    bound = src["bound_used"]
                strict = src["strict_improvement"] == "true"
                rows.append({
                    "m": str(m),
                    "d": str(d),
                    "parity": "odd character" if src["parity_a"] == "1" else "even character",
                    "m_type": "prime" if prime(m) else "composite",
                    "D34_local_candidate_found": found,
                    "D34_candidate_t0": cand_t,
                    "D34_candidate_y0": cand_y,
                    "D34_candidate_lambda": cand_lam,
                    "strict_improvement_over_9_32": str(strict).lower(),
                    "bound_used_for_D34": bound,
                    "certified_D1_pair_t0": pair_t,
                    "certified_D1_pair_y0": pair_y,
                    "certified_D1_pair_lambda": pair_lam,
                    "certificate": src.get("all_regions_certificate", src.get("certificate_source", "")),
                })
    rows.sort(key=lambda r: (int(r["m"]), int(r["d"])))
    if len(rows) != 122 or len({(r["m"], r["d"]) for r in rows}) != 122:
        raise RuntimeError(f"Expected 122 distinct character rows, got {len(rows)}")

    fields = list(rows[0])
    CSV_OUT.parent.mkdir(parents=True, exist_ok=True)
    with CSV_OUT.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields)
        writer.writeheader()
        writer.writerows(rows)

    wins = [r for r in rows if r["strict_improvement_over_9_32"] == "true"]
    prime_wins = [r for r in wins if r["m_type"] == "prime"]
    comp_wins = [r for r in wins if r["m_type"] == "composite"]
    lines = [
        "# Tabla completa para D=3/4, 3 <= m <= 199",
        "",
        f"Se incluyen {len(rows)} caracteres reales primitivos, con una fila por discriminante `d` (los casos `d=+m` y `d=-m` se mantienen separados). Hay {len(wins)} mejoras estrictas sobre `9/32`: {len(prime_wins)} con conductor primo y {len(comp_wins)} con conductor compuesto.",
        "",
        "Cuando la búsqueda local no encontró un par admisible, la cota aplicada es la trivial `9/32`. Esto no prueba que no exista otro par que mejore esa cota. Los pares D=1 certificados se incluyen al final de cada fila como referencia; son certificados de no anulación, pero solo producen una mejora para D=3/4 si satisfacen la condición estricta correspondiente.",
        "",
        "| m | d | Carácter | Tipo de m | Candidato D=3/4 | t₀ | y₀ | λ=t₀+y₀²/2 | Mejora estricta | Cota usada |",
        "|---:|---:|:---|:---|:---:|---:|---:|---:|:---:|---:|",
    ]
    for r in rows:
        if r["D34_local_candidate_found"] == "true":
            candidate, t0, y0, lam = "sí", r["D34_candidate_t0"], r["D34_candidate_y0"], r["D34_candidate_lambda"]
        else:
            candidate, t0, y0, lam = "no", "—", "—", "—"
        status = "sí" if r["strict_improvement_over_9_32"] == "true" else "no"
        lines.append(f"| {r['m']} | {r['d']} | {r['parity']} | {r['m_type']} | {candidate} | {t0} | {y0} | {lam} | {status} | {r['bound_used_for_D34']} |")
    lines += [
        "",
        "The last three columns in the CSV give the D=1 certified pair for every row, even when it does not yield a strict D=3/4 improvement. The CSV also records certificate paths and the local-search candidate fields.",
    ]
    MD_OUT.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote {len(rows)} rows; strict improvements={len(wins)} (prime={len(prime_wins)}, composite={len(comp_wins)}).")
    print(CSV_OUT)
    print(MD_OUT)


if __name__ == "__main__":
    main()
