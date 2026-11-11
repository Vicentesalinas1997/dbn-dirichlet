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

## Completed campaign and whole-range reproduction

The current campaign contains 259 groups: 242 for D=1 and 17 distinct
D=3/4 variants. Every selected group used a newly generated GP mesh followed
by Arb at 256 bits. `results/new_mesh_m400.csv` lists the exact inputs,
margins, block counts, stage timings and certificate hashes. The summary
and index are in the same folder. The 2026-11-11 review checked these saved
records and recomposed their domains; it did not repeat the function evaluations.

Run `scripts/run_campaign.py --output runs/new_mesh_m400 --max-m 400`
with the project Python to regenerate all selected groups sequentially.
The output directory must be new, or belong to that same campaign for a
resume. `--min-m` and `--max-m` select a smaller conductor range.
Use `scripts/check_campaign.py --runs runs/new_mesh_m400` to check
completed records, optionally with the same conductor range. A new valid
mesh can have different certificate hashes from the published run.

The full new-mesh archive is obtained from the authors; its checksum is in
`results/new_mesh_m400_archive.json`. Extract it inside `numerics/`.
The earlier archive and `check_paper_numerics.py` retain their original
256-group selection and are documented as historical. Neither route
repeats Platt's verification, the analytic estimates, or the initial global
strip hypothesis for D=3/4.
