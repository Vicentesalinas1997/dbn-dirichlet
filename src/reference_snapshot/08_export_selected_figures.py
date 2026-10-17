#!/usr/bin/env python3
"""Copy plots for the one selected (m,d) candidate into a manuscript img folder.

This does not run PARI/GP or generate plots for the conductor scan. It only
assembles figures that have already been produced for selected_candidate.json.
"""

from __future__ import annotations

import argparse
import json
import shutil
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "output"
CONFIG = json.loads((OUT / "selected_candidate.json").read_text(encoding="utf-8"))
M, D = int(CONFIG["m"]), int(CONFIG["d"])
TAG = f"m{M}_d{D}"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--img-dir", type=Path,
                        default=HERE.parent / "UPPER_BOUND_ON_THE_L_DIRICHLET_DE_BRUIJN_NEWMANN_CONSTANT-2" / "img")
    parser.add_argument("--section-tex", action="store_true",
                        help="also copy the generated Section 7 source into the manuscript folder")
    args = parser.parse_args()
    target_dir = args.img_dir
    target_dir.mkdir(parents=True, exist_ok=True)
    selected_figures = OUT / f"figures_{TAG}"
    gp_figures = OUT / "gp_region_a_full_boundary_time" / "figures"
    sources = {
        f"Euler_Product_Comparison_{TAG}.png": selected_figures / f"euler_product_{TAG}.png",
        f"Left_Edge_f0_ft0_{TAG}.png": selected_figures / f"left_edge_f0_ft0_{TAG}.png",
        f"Error_Bounds_{TAG}.png": selected_figures / f"error_bounds_{TAG}.png",
        f"Verification_Region_Coverage_{TAG}.png": selected_figures / f"region_coverage_{TAG}.png",
        f"Region_A_Complex_Boundary_t0_{TAG}.png": gp_figures / "complex_boundary_t0.png",
        f"Region_A_Complex_Boundary_final_{TAG}.png": gp_figures / "complex_boundary_final.png",
        f"Region_A_Temporal_Steps_{TAG}.png": gp_figures / "temporal_step_size.png",
        f"Region_A_Mesh_Evolution_{TAG}.png": gp_figures / "mesh_point_evolution.png",
        f"Region_A_Derivative_Bounds_{TAG}.png": gp_figures / "derivative_bounds_over_time.png",
        f"Region_A_Error_Residual_{TAG}.png": gp_figures / "error_residual_vs_total.png",
        f"Region_A_Error_Components_{TAG}.png": gp_figures / "error_components.png",
        f"Fig5_Replication_Lm_{M}_d{D}.png": OUT / "figures" / f"Fig5_Replication_Lm_{M}_d{D}.png",
        f"Fig6_Replication_Lm_{M}_d{D}.png": OUT / "figures" / f"Fig6_Replication_Lm_{M}_d{D}.png",
    }
    copied = []
    missing = []
    for name, source in sources.items():
        if not source.exists():
            missing.append(str(source))
            continue
        destination = target_dir / name
        shutil.copy2(source, destination)
        copied.append(str(destination))
    if args.section_tex:
        source = HERE / "Section_7_Numerical_Implementation.tex"
        destination = target_dir.parent / "Section_7_Numerical_Implementation.tex"
        shutil.copy2(source, destination)
        copied.append(str(destination))
    print(json.dumps({"m": M, "d": D, "copied": copied, "not_available": missing}, indent=2))


if __name__ == "__main__":
    main()
