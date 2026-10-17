#!/usr/bin/env python3
"""Locally refine screened (t0,y0) pairs for D in {3/4,5/6,1}.

This is an exploratory floating-point search. It starts from the best
available screened candidate (including earlier dense scans through m=20000),
searches and recentres a local t/y mesh, and checks the first region-(b)
block, the D-dependent upper edge, and the analytic far tail. It does not
certify region (a), all finite b-blocks, or any inequality with interval
arithmetic. Thus its output is a list of the best pairs found by this finite
search, not a proof of global optimality.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import csv
from fractions import Fraction
import json
import math
import os
from pathlib import Path

import screening_core as core

HERE = Path(__file__).resolve().parent
X_CSV = HERE / "output" / "X_candidates_all.csv"
SEED_CSV = HERE / "output" / "lambda_candidates_all.csv"
OUTPUT = HERE / "output" / "best_pairs_by_D_local_mesh.csv"
DS = [("3/4", 0.75), ("5/6", 5 / 6), ("1", 1.0)]
SMALL_CANDIDATES = HERE.parent / "Polymath D criterio" / "L_D_optimization"

_OPT: dict[str, object] = {}


def top_at_D(t: float, D: float, prod: dict, Mlo: int, Mhi: int) -> dict:
    lo, hi = max(core.X, core.xm(Mlo, t)), core.xm(Mhi + 1, t)
    # We screen the larger rectangle [y0,D], which contains the required
    # region. Split the reflected sum at Mlo as in the Arb certificate:
    # use q^{-D/2} n^D below Mlo and an integral tail above it.
    sig, g, kap = core.params(t, D, lo)
    nu = core.M_COND * t / 16
    q = core.sum_bound(t, sig, Mhi, True) - 1
    q += g * core.sum_bound(t, sig - D - kap, Mlo, True)
    if Mhi > Mlo:
        q += (math.exp(core.AM * D)
              / (1 - nu / Mlo**2) ** (D / 2)
              * core.tail_sum(t, sig - kap, Mlo, Mhi))
    err = core.analytic_error(t, D, lo, hi, Mhi)
    return {"Q": q, "margin": core.sector(prod, q) - prod["U"] * err,
            "error": err, "Mlo": Mlo, "Mhi": Mhi}


def seed_lookup(path: Path, include_auxiliary: bool = True) -> dict[tuple[int, int], dict[str, str]]:
    with path.open(newline="", encoding="utf-8") as f:
        out = {}
        for row in csv.DictReader(f):
            r = dict(row)
            # Accept both the original parameter-screen CSV (lambda_L) and
            # this script's own output (lambda), so a completed pass can be
            # fed back in for another local-refinement round.
            if not r.get("lambda_L") and r.get("lambda"):
                r["lambda_L"] = r["lambda"]
            r.setdefault("P", r.get("P_cutoff", "5"))
            out[(int(r["m"]), int(r["d"]))] = r
    if not include_auxiliary:
        return out
    # Some earlier focused scans used a much denser (t,y)-mesh than the
    # all-conductor menu.  Retain the best of those already-screened points
    # as additional starting points; otherwise the local refinement below
    # could miss a known candidate outside the menu seed's small neighbourhood.
    for candidate_path in (
        HERE / "output" / "lambda_candidates_m20k_expanded.csv",
        HERE / "output" / "lambda_candidates_m19860_dense_full_b.csv",
        HERE / "output" / "lambda_candidates_m19860_dense.csv",
    ):
        if not candidate_path.exists():
            continue
        with candidate_path.open(newline="", encoding="utf-8") as f:
            for r in csv.DictReader(f):
                if not r.get("lambda_L") or not r.get("t0") or not r.get("y0"):
                    continue
                try:
                    key = (int(r["m"]), int(r["d"]))
                    lam = float(Fraction(r["lambda_L"]))
                    old = out.get(key)
                    old_lam = (float(Fraction(old["lambda_L"]))
                               if old and old.get("lambda_L") else math.inf)
                except (KeyError, ValueError, ZeroDivisionError):
                    continue
                if lam < old_lam:
                    out[key] = {
                        "m": str(key[0]), "d": str(key[1]),
                        "t0": r["t0"], "y0": r["y0"],
                        "lambda_L": r["lambda_L"],
                        "P": r.get("P_cutoff", r.get("P", "5")),
                    }
    # Use the later, already-refined small-conductor candidates where available
    # instead of their older 21-pair-menu seeds.
    for path in SMALL_CANDIDATES.glob("m*_d*/candidate.json"):
        try:
            obj = json.loads(path.read_text(encoding="utf-8"))
            m, d = int(obj["m"]), int(obj["d"])
            out[(m, d)] = {
                "m": str(m), "d": str(d), "t0": str(obj["t0"]),
                "y0": str(obj["y0"]), "lambda_L": str(obj["lambda_screen"]),
                "P": str(obj.get("Euler_prime_cutoff", 5)),
            }
        except (KeyError, ValueError, json.JSONDecodeError):
            continue
    # The fixed-t Arb refinement is the sharpest retained b/c candidate for m=3.
    m3_refined = (SMALL_CANDIDATES.parent / "L_D_fixed_t_lower_y_refine_1223835"
                  / "m3_d-3" / "certificate.json")
    if m3_refined.exists():
        obj = json.loads(m3_refined.read_text(encoding="utf-8"))
        r = obj["parameters"]
        out[(3, -3)] = {"m": "3", "d": "-3", "t0": r["t0"],
                        "y0": r["y0"], "lambda_L": obj["lambda_exact"],
                        "P": str(r.get("Euler_prime_cutoff", 5))}
    return out


def char_x_lookup(path: Path, min_m: int, max_m: int) -> list[dict[str, str]]:
    with path.open(newline="", encoding="utf-8") as f:
        return [r for r in csv.DictReader(f)
                if min_m <= int(r["m"]) <= max_m]


def local_t_values(t_seed: float, t_step: float, t_radius: float) -> list[float]:
    n = math.floor(t_radius / t_step + 1e-10)
    vals = {round(t_seed + j * t_step, 10) for j in range(-n, n + 1)}
    vals.add(round(t_seed, 10))
    return sorted(t for t in vals if 0 < t < 0.5)


def local_pair_mesh(t_seed: float, y_seed: float, seed_lam: float,
                    D: float, t_step: float, y_step: float,
                    t_radius: float, y_extra: float) -> list[tuple[float, float]]:
    """Build an objective-ordered local mesh strictly below the cap/seed."""
    cap = D * D / 2
    target = min(seed_lam, cap)
    out: set[tuple[float, float]] = set()
    for t in local_t_values(t_seed, t_step, t_radius):
        # Search only candidates that can improve the seed (or enter the D cap).
        budget = min(target - t, 0.5 * (D * D))
        if budget <= 0:
            continue
        ymax = min(D - 1e-9, y_seed + y_extra,
                   math.sqrt(max(0.0, 2 * budget - 1e-12)))
        if ymax < y_step:
            continue
        ny = math.floor(ymax / y_step + 1e-10)
        for j in range(1, ny + 1):
            y = round(j * y_step, 10)
            lam = t + y * y / 2
            if lam < cap and lam < target - 1e-12:
                out.add((t, y))
    # Include the menu seed as a fallback; it can be the best mesh point.
    if seed_lam < cap and 0 < y_seed < D:
        out.add((t_seed, y_seed))
    return sorted(out, key=lambda p: (p[0] + p[1] ** 2 / 2, p[0], p[1]))


def check_candidate(m: int, d: int, X: float, t: float, y: float,
                    D: float, P: int, block_ratio: float,
                    tail_margin_target: float) -> dict | None:
    cap = D * D / 2
    lam = t + y * y / 2
    if not (0 < t < 0.5 and 0 < y < D and lam < cap):
        return None
    K = core.K
    Mhi = max(K, math.floor(K * block_ratio))
    prod = core.product(t, y, P)
    # The tail is independent of the finite block and is usually a cheaper
    # rejection test than building the block's long convolution arrays.
    tail = core.choose_tail(t, y, prod, margin_target=tail_margin_target)
    if tail is None or not tail["monotone"] or tail["margin"] <= tail_margin_target:
        return None
    # Retain a candidate only if the entire initial block passes; if not,
    # subdivide it as in the earlier screening code until a first block passes.
    while True:
        top = top_at_D(t, D, prod, K, Mhi)
        if top["margin"] <= 0:
            return None
        bot = core.bottom(t, y, P, K, Mhi, prod)
        if bot["margin"] > 0:
            break
        if Mhi == K:
            return None
        Mhi = max(K, (K + Mhi) // 2)
    return {"first_block_Mlo": K, "first_block_Mhi": Mhi,
            "first_block_bottom_margin": bot["margin"],
            "first_block_top_margin_D": top["margin"],
            "first_block_error_bottom": bot["error"],
            "first_block_error_top": top["error"],
            "tail_M1": tail["M1"], "tail_X1": tail["X1"],
            "tail_margin": tail["margin"], "tail_error": tail["errors"],
            "P": P}


def initialize_worker(x_map: dict[tuple[int, int], str], seed_map: dict,
                      D_label: str, D: float, args_dict: dict) -> None:
    global _OPT
    _OPT = dict(x_map=x_map, seed_map=seed_map, D_label=D_label, D=D,
                args=args_dict)


def refine_one(xrow: dict[str, str]) -> dict[str, object] | None:
    m, d = int(xrow["m"]), int(xrow["d"])
    D, D_label = float(_OPT["D"]), str(_OPT["D_label"])
    options = _OPT["args"]
    seed = _OPT["seed_map"].get((m, d))
    if not seed or not seed.get("t0") or not seed.get("y0"):
        return None
    # Consolidated candidate tables store exact rational strings such as
    # ``49/200``; parse those through Fraction before converting to float.
    t_seed, y_seed = float(Fraction(seed["t0"])), float(Fraction(seed["y0"]))
    seed_lam = float(Fraction(seed["lambda_L"]))
    # For D<1, search also from seeds slightly above the geometric cap so a
    # nearby local pair can enter the admissible region.
    if seed_lam >= D * D / 2 + float(options["max_seed_excess"]):
        return None
    X = float(_OPT["x_map"][(m, d)])
    # By default preserve the prime cutoff attached to the seed.  An explicit
    # override is useful when comparing Euler-product cutoffs on the same
    # conductor/time-height mesh.
    P = int(options.get("P_override") or seed.get("P", options["P"]))
    P_values = list(options.get("P_menu") or [P])
    if P not in P_values:
        P_values.insert(0, P)
    mesh = local_pair_mesh(t_seed, y_seed, seed_lam, D,
                           float(options["t_step"]), float(options["y_step"]),
                           float(options["t_radius"]), float(options["y_extra"]))
    if not mesh:
        return {"m": m, "d": d, "parity_a": 0 if d > 0 else 1,
                "D": D_label, "t0": "", "y0": "", "lambda": "",
                "seed_t0": seed["t0"], "seed_y0": seed["y0"],
                "seed_lambda": seed["lambda_L"], "tested_mesh_pairs": 0,
                "status": "local mesh contains no pair below the strict D cap"}
    k0 = math.floor(math.sqrt(m * X / (4 * math.pi)))
    max_P = max(P_values)
    divisor_scale = math.prod(p for p in core.primes_at_most(max_P) if m % p)
    core.configure(m, d, X, max_sum=int(options["max_sum"]),
                   max_character_index=divisor_scale * max(k0, math.floor(k0 * float(options["block_ratio"]))))

    def first_passing_pair(t: float, y: float):
        for prime_cutoff in P_values:
            checked = check_candidate(m, d, X, t, y, D, prime_cutoff,
                                      float(options["block_ratio"]),
                                      float(options["tail_margin_target"]))
            if checked is not None:
                return prime_cutoff, checked
        return None

    # First try to retain a cutoff that already works for the seed.  Holding
    # that cutoff fixed makes the two-parameter mesh much cheaper; if the seed
    # fails for every cutoff, the full menu remains active for each trial pair.
    if seed_lam < D * D / 2:
        seed_cutoff = first_passing_pair(t_seed, y_seed)
        if seed_cutoff is not None:
            P_values = [seed_cutoff[0]]

    best = None
    for t, y in mesh:
        passing = first_passing_pair(t, y)
        if passing is not None:
            used_P, checked = passing
            best = (t, y, used_P, checked)
            break  # mesh is ordered by lambda
    if best is None:
        # Preserve an admissible seed if it passes this D's upper-edge test.
        if seed_lam < D * D / 2:
            passing = first_passing_pair(t_seed, y_seed)
            if passing is not None:
                used_P, checked = passing
                best = (t_seed, y_seed, used_P, checked)
    # Re-centre at each improvement and continue downhill.  This catches
    # candidates that lie just beyond the edge of the original seed window,
    # while keeping the search finite and reproducible.
    tested = set(mesh)
    refinement_rounds = 0
    max_refinement_rounds = 10
    while best is not None and refinement_rounds < max_refinement_rounds:
        best_t, best_y, _, _ = best
        best_lam = best_t + best_y * best_y / 2
        next_mesh = local_pair_mesh(
            best_t, best_y, best_lam, D,
            float(options["t_step"]), float(options["y_step"]),
            float(options["t_radius"]), float(options["y_extra"]),
        )
        next_mesh = [pair for pair in next_mesh
                     if pair not in tested
                     and pair[0] + pair[1] * pair[1] / 2 < best_lam - 1e-12]
        improved = None
        for t, y in next_mesh:
            tested.add((t, y))
            passing = first_passing_pair(t, y)
            if passing is not None:
                used_P, checked = passing
                improved = (t, y, used_P, checked)
                break  # next_mesh is ordered by lambda
        if improved is None:
            break
        best = improved
        refinement_rounds += 1
    if best is None:
        return {"m": m, "d": d, "parity_a": 0 if d > 0 else 1,
                "D": D_label, "t0": "", "y0": "", "lambda": "",
                "seed_t0": seed["t0"], "seed_y0": seed["y0"],
            "seed_lambda": seed["lambda_L"],
            "tested_mesh_pairs": len(mesh), "status": "no local-mesh pair passed first b-block and c-tail screens"}
    t, y, used_P, checked = best
    lam = t + y * y / 2
    return {"m": m, "d": d, "parity_a": 0 if d > 0 else 1,
            "D": D_label, "t0": str(Fraction(str(t))),
            "y0": str(Fraction(str(y))), "lambda": str(Fraction(str(t)) + Fraction(str(y))**2 / 2),
            "lambda_float": lam, "X_candidate": X,
            "seed_t0": seed["t0"], "seed_y0": seed["y0"],
            "seed_lambda": seed["lambda_L"],
            "tested_mesh_pairs": len(tested),
            "iterative_refinement_rounds": refinement_rounds,
            "refinement_round_limit_reached": refinement_rounds == max_refinement_rounds,
            "P_menu_tested": ",".join(map(str, P_values)),
            **checked,
            "region_a_status": "not checked; run the D-specific GP barrier test",
            "all_finite_region_b_blocks_status": "not checked by this local screen",
            "arithmetic_status": "ordinary floating point; exploratory candidate only"}


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--min-m", type=int, default=3)
    p.add_argument("--max-m", type=int, default=400000)
    p.add_argument("--D", choices=["3/4", "5/6", "1", "all"], default="all")
    p.add_argument("--x-csv", type=Path, default=X_CSV)
    p.add_argument("--seed-csv", type=Path, default=SEED_CSV)
    p.add_argument("--seed-only", action="store_true",
                   help="use only the supplied seed CSV; do not merge older candidate files")
    p.add_argument("--output", type=Path, default=OUTPUT)
    p.add_argument("--workers", type=int, default=min(8, os.cpu_count() or 1))
    p.add_argument("--progress-every", type=int, default=1000)
    p.add_argument("--chunksize", type=int, default=1,
                   help="number of character jobs assigned per worker batch")
    p.add_argument("--P", type=int, default=5)
    p.add_argument("--P-override", type=int,
                   help="force this Euler-product prime cutoff for every seed")
    p.add_argument("--P-menu", default="",
                   help="try Euler-product prime cutoffs in order, e.g. 5,7,11,17")
    p.add_argument("--max-sum", type=int, default=250000)
    p.add_argument("--block-ratio", type=float, default=1.08)
    p.add_argument("--t-step", type=float, default=0.005)
    p.add_argument("--y-step", type=float, default=0.005)
    p.add_argument("--t-radius", type=float, default=0.04)
    p.add_argument("--y-extra", type=float, default=0.03)
    p.add_argument("--max-seed-excess", type=float, default=0.08)
    p.add_argument("--tail-margin-target", type=float, default=0.02)
    args = p.parse_args()
    if not (3 <= args.min_m <= args.max_m <= 400000):
        p.error("require 3 <= min-m <= max-m <= 400000")
    if args.workers < 1 or args.chunksize < 1 or args.t_step <= 0 or args.y_step <= 0:
        p.error("workers, chunksize, and mesh steps must be positive")
    xrows = char_x_lookup(args.x_csv, args.min_m, args.max_m)
    seeds = seed_lookup(args.seed_csv, include_auxiliary=not args.seed_only)
    try:
        p_menu = [int(q.strip()) for q in args.P_menu.split(",") if q.strip()]
    except ValueError:
        p.error("--P-menu must be a comma-separated list of integers")
    if any(q < 2 for q in p_menu):
        p.error("all --P-menu cutoffs must be at least 2")
    x_map = {(int(r["m"]), int(r["d"])): r["X_star_candidate"] for r in xrows}
    args_dict = {"P": args.P, "P_override": args.P_override, "P_menu": p_menu,
                 "max_sum": args.max_sum,
                 "block_ratio": args.block_ratio, "t_step": args.t_step,
                 "y_step": args.y_step, "t_radius": args.t_radius,
                 "y_extra": args.y_extra, "max_seed_excess": args.max_seed_excess,
                 "tail_margin_target": args.tail_margin_target}
    selected_Ds = DS if args.D == "all" else [pair for pair in DS if pair[0] == args.D]
    all_results: list[dict[str, object]] = []
    for D_label, D in selected_Ds:
        eligible = [r for r in xrows
                    if (int(r["m"]), int(r["d"])) in seeds
                    and seeds[(int(r["m"]), int(r["d"]))].get("t0")
                    and float(Fraction(seeds[(int(r["m"]), int(r["d"]))]["lambda_L"]))
                    < D * D / 2 + args.max_seed_excess]
        with ProcessPoolExecutor(max_workers=args.workers,
             initializer=initialize_worker,
             initargs=(x_map, seeds, D_label, D, args_dict)) as pool:
            rows: list[dict[str, object]] = []
            for i, result in enumerate(pool.map(refine_one, eligible, chunksize=args.chunksize), 1):
                if result is not None:
                    rows.append(result)
                if args.progress_every and i % args.progress_every == 0:
                    print(f"D={D_label}: refined {i}/{len(eligible)} seed rows; latest m={eligible[i-1]['m']}", flush=True)
        passing = [r for r in rows if r.get("lambda")]
        max_m = max((int(r["m"]) for r in passing), default=None)
        print(json.dumps({"D": D_label, "seed_rows_considered": len(eligible),
                          "local_mesh_candidates": len(passing),
                          "largest_candidate_m": max_m,
                          "best_examples": sorted(passing, key=lambda r: float(r["lambda_float"]))[:5]},
                         indent=2), flush=True)
        all_results.extend(rows)
        # Keep a per-D checkpoint so a long all-D run remains inspectable.
        dtag = D_label.replace("/", "_")
        doutput = args.output.with_name(f"{args.output.stem}_D_{dtag}{args.output.suffix}")
        doutput.parent.mkdir(parents=True, exist_ok=True)
        dfields = sorted({k for row in rows for k in row})
        with doutput.open("w", newline="", encoding="utf-8") as f:
            writer = csv.DictWriter(f, fieldnames=dfields)
            writer.writeheader()
            writer.writerows(rows)
        print(f"Checkpoint written: {doutput}", flush=True)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    fields = sorted({k for row in all_results for k in row})
    with args.output.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=fields)
        writer.writeheader()
        writer.writerows(all_results)
    summary = {"conductors": [args.min_m, args.max_m],
               "D_values": [label for label, _ in selected_Ds],
               "seed_file": str(args.seed_csv),
               "X_file": str(args.x_csv),
               "local_mesh": {"t_step": args.t_step, "y_step": args.y_step,
                              "t_radius": args.t_radius, "y_extra": args.y_extra,
                              "P_menu": p_menu or [args.P],
                              "max_refinement_rounds": 10},
               "seed_sources": [str(args.seed_csv),
                                "lambda_candidates_m20k_expanded.csv",
                                "lambda_candidates_m19860_dense_full_b.csv",
                                "small-conductor Arb-refined candidate files"],
               "screens": "first region-(b) block, D upper edge, and c-tail only; floating point",
               "region_a": "not checked; GP is still required",
               "output_csv": str(args.output),
               "rows": len(all_results)}
    args.output.with_name(args.output.stem + "_summary.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {args.output}")


if __name__ == "__main__":
    main()
