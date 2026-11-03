# From parameters to a numerical bound

Run commands from `numerics/`. Each stage has a different mathematical role.

| Stage | Files | Output and interpretation |
| --- | --- | --- |
| 1. Discover a candidate | `search/01_select_all_X.py`, `02_screen_parameters_all.py`, optional local/robust refinements | Floating-point candidate X,t0,y0; not a bound |
| 2. Export exact inputs | `search/03_export_gp_config.py` or `inputs/paper_parameters.json` | JSON config; the latter reproduces retained inputs without repeating their search |
| 3. Build subdivisions | `mesh_generation/prepare.py`, `region_a.gp` | New PARI/GP polygons, spatial subdivisions and time nodes |
| 4. Evaluate and enclose | `scripts/certify_region_a.py`, `src/verification/` | Arb enclosures including Taylor, spatial and temporal errors for region (a) and the full left edge |
| 5. Check intermediate blocks and tail | `src/reference_snapshot/05_certify_regions_bc.py` and its dependencies | Arb checks of regions (b),(c) |
| 6. Compose | `src/verification/composition.py` | Exact input/domain agreement and the combined numerical bound |
| 7. Check a new experiment | `scripts/check_experiment.py` | Input, mesh and component hashes, exact parameters and stored positive margins |
| 8. Inspect archived evidence | `scripts/check_paper_numerics.py` for the selected archive | Saved-record checking; it is distinct from stages 3–6 |

## Regenerate the calculation for a retained choice

Install the pinned Python requirements and PARI/GP. No results archive is
needed for this route. The retained configurations include the Euler primes,
M1 and geometry, not just (t0,y0).

```sh
.venv/bin/python scripts/run_from_parameters.py --case-id D1_m4_d-4 --output runs/m4_from_parameters
```

The runner generates a new GP mesh and executes the interval stages in order.
Its new directory contains `input_parameters.json`, frozen verifier code,
`candidate/selected_candidate.json`, the generated `.gp` input and CSV meshes,
stage logs, `producer_manifest.json`, `run_state.json`, and, only on success,
`combined_certificate.json`. Read the latter's exact bound and covered caps. To check the saved new output:

```sh
.venv/bin/python scripts/check_experiment.py runs/m4_from_parameters
```

That command reads records and hashes; it does not repeat the calculations.
An existing directory is rejected. A GP load check or a positive GP diagnostic
alone must not be reported as `passed_numerical_regions`.

`--config path/to/selected_candidate.json` accepts a new exported candidate
instead. The [search instructions](search/README.md) show that route. Searching
again can select different parameters or fail; no global optimality or exact
reconstruction of the original search history is claimed.

## Re-evaluate on the original subdivisions

Obtain the separate archive, extract it here, and use:

```sh
.venv/bin/python scripts/replay_frozen_m400.py --case-id D1_m4_d-4 --output runs/m4_original_mesh
```

This repeats the interval calculations on the preserved subdivisions. The
original frozen sources remain unchanged and are imported in subprocesses.
The independently generated-mesh route above uses the maintained kernels.
Neither route reproduces Platt's GRH verification or proves the analytic
approximation and the initial global strip for D=3/4.

The 256 reported parameter groups were previously re-evaluated using saved
meshes. Testing a new mesh-generation route for one case does not mean that
all 256 meshes or all heuristic searches have been regenerated.

The [m4 integration record](results/new_mesh_m4.json) reports the new-mesh
route actually executed. Search, screening and exact export were also checked
for m4, as were small explicit-seed refinement and bounded robust-search
examples. The newly discovered candidates were not separately passed through
a second full GP/Arb run; the complete integration test used the retained
paper parameters.
