# Numerical calculations and reproduction

Run commands from the parent **`numerics/` directory**. Read
[the workflow](../WORKFLOW.md) for the order from search to the final numerical
bound; [CODE_MAP.md](CODE_MAP.md) identifies the programs.

## Installation

```sh
python3.12 -m venv .venv
.venv/bin/pip install -r environment/requirements.txt
```

For new meshes, also install PARI/GP and put `gp` on PATH, or use the runner's
`--gp /path/to/gp` option. The pinned Python environment uses python-flint and
NumPy. The local new-mesh integration test used PARI/GP 2.17.2.

## A. Calculate from exact parameters and generate new meshes

No numerical data archive is needed. The exact retained configurations are
included in `inputs/paper_parameters.json`:

```sh
.venv/bin/python scripts/run_from_parameters.py --case-id D1_m4_d-4 --output runs/m4_new_mesh
```

The output directory must be new. This prepares the GP input, generates new
subdivisions, evaluates region (a) and the full left edge with Arb, verifies
regions (b),(c), and composes the results. Logs, frozen sources and the final
certificate remain in the new directory. A failed stage is not a bound.
Check its saved output with
`python scripts/check_experiment.py runs/m4_new_mesh` using the same virtual environment.

To discover new inputs first, follow [search/README.md](../search/README.md).
Then supply the exported JSON using `--config` instead of `--case-id`.
The discovery tools use floating point and a finite search menu. They need
not recover the paper's parameters or a globally optimal pair.

## B. Repeat calculations on the stored meshes

Obtain `m400_reviewer_bundle_20261103.tar.zst` and its `.sha256` sidecar from
the authors. The archive is approximately 342 MiB. Verify and extract it
**inside `numerics/`**:

```sh
shasum -a 256 -c m400_reviewer_bundle_20261103.tar.zst.sha256
zstd -dc m400_reviewer_bundle_20261103.tar.zst | tar -xf -
.venv/bin/python scripts/replay_frozen_m400.py --case-id D1_m4_d-4 --output runs/m4_stored_mesh
```

This route uses the frozen sources and subdivisions from the selected run,
but computes new interval values. Select `D1_m7_d-7` for parent composition
or `D34_m111_d-111` for cap restriction. Use `--all` instead of `--case-id`
to repeat all 256 groups sequentially. No PARI/GP execution is needed here.

## C. Check saved results without repeating the calculations

After extracting the archive:

```sh
.venv/bin/python scripts/check_paper_numerics.py
```

The checker verifies selected records, component and input hashes, exact
parameters and stored coverage/margins. It does not evaluate L-functions or
modify saved runs. The small reference comparisons are compact extracts of
successful records; their numerical values and original-record hashes are
retained, without old filesystem paths.

The [results table](../results/README.md) is readable without the archive.
It reports 242 reference groups and 14 variants, not 484 separate numerical
experiments. The reported archive campaign used 256-bit Arb arithmetic.
The whole 256-case search and mesh generation have not been repeated for
this update. The analytic approximation, Platt's verification and the
D=3/4 global strip remain mathematical inputs.
