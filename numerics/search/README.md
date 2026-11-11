# Candidate discovery (Python, floating point)

This stage proposes parameters. It does not establish a zero-free region.
Run from `numerics/`, use a new output directory, and use one worker for the
examples below. A new search need not recover the retained paper pairs.

```sh
.venv/bin/python search/01_select_all_X.py --min-m 4 --max-m 4 --output runs/discovery_m4/X.csv
.venv/bin/python search/02_screen_parameters_all.py --min-m 4 --max-m 4 --workers 1 --x-csv runs/discovery_m4/X.csv --output runs/discovery_m4/pairs.csv
.venv/bin/python search/03_export_gp_config.py --m 4 --d -4 --D 1 --x-csv runs/discovery_m4/X.csv --parameters-csv runs/discovery_m4/pairs.csv --gp-output runs/discovery_m4/selected_candidate.gp --json-output runs/discovery_m4/selected_candidate.json
```

The first command ranks a finite Euler product inside the verified-height
window. The second tests a finite menu of (t0,y0) against floating-point
initial-block and tail estimates. The third exports the selected candidate
as exact input strings. If no pair survives, the export stops; that is not
evidence that no admissible pair exists.

To examine a local menu around a seed, `15_refine_best_pairs_by_D.py` accepts
explicit `--x-csv`, `--seed-csv`, `--output`, `--workers 1` and `--seed-only`.
The reader edition always uses only the explicit seed CSV; `--seed-only`
is retained for compatibility with the original command interface. For example:

```sh
.venv/bin/python search/15_refine_best_pairs_by_D.py --min-m 4 --max-m 4 --D 1 --workers 1 --seed-only --x-csv runs/discovery_m4/X.csv --seed-csv runs/discovery_m4/pairs.csv --output runs/discovery_m4/refined.csv
```

`17_select_robust_X.py` supplies the alternative small-conductor search using
three-point minima; supply `--x-csv` explicitly; consult `--help`. Robust output can be passed
as both CSV arguments of the exporter; only rows passing its b/c screen are selected. The local refinement and robust-search
sources are included for method inspection; their entire search ranges have
not been rerun for this packaging update. They are not substitutes for the
final interval checks. `screening_core.py` and `quadratic_characters.py` are
their numerical dependencies. Defaults are serial and limited to the paper's
range where applicable. The height coefficient in `01_select_all_X.py`
depends on the parity of the conductor, not the character.

After exporting a candidate, run the full calculation:

```sh
.venv/bin/python scripts/run_from_parameters.py --config runs/discovery_m4/selected_candidate.json --output runs/discovery_m4_checked
```

This regenerates the PARI/GP subdivisions before executing Arb. A failed
candidate remains failed; only a passed final numerical check supplies a
numerical bound, conditional on the analytic inputs described in the paper.

For a bounded local search that keeps the retained $X$ fixed for
`D1_m4_d-4`, use `18_optimize_m4_fixed_X.py`. It explores joint horizontal,
vertical and diagonal changes in $(t_0,y_0)$, considers only points with lower
$\lambda_L$ than the current center, and halves the step when a neighborhood
does not improve the best screened point. It uses the existing finite-block
and tail screens from `15_refine_best_pairs_by_D.py`; a screen pass is not a
certificate and does not check region (a). The CSV is checkpointed after each
evaluation and can be resumed with identical $X$ and $D$:

```sh
.venv/bin/python search/18_optimize_m4_fixed_X.py \
  --output runs/m4_local/lambda_search.csv \
  --max-evaluations 500 --step 0.01 --min-step 0.0001 --D 1
.venv/bin/python search/18_optimize_m4_fixed_X.py \
  --output runs/m4_local/lambda_search.csv --resume \
  --max-evaluations 1000 --step 0.01 --min-step 0.0001 --D 1
```

To certify a promising pair, first export its exact parameters using
`03_export_gp_config.py`, preserving the fixed `X` from
`inputs/paper_parameters.json`, then run `scripts/run_from_parameters.py`
with that JSON configuration. The local search makes no claim of global
optimality and a failed local search does not imply infeasibility.

`scripts/refine_strip_bounds.py --plan` lists current D=1 pairs at or above
9/32 for an optional further search. It reads the current result table, not
the historical 256-group selection. Running its search is optional and does
not form part of reproducing the retained paper bounds.
