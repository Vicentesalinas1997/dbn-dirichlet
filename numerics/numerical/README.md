# Installation and reproduction

Run commands from **`numerics/`**. The [workflow](../WORKFLOW.md) gives the
mathematical role of each step; [CODE_MAP.md](CODE_MAP.md) identifies its source.

## Install

```sh
python3.12 -m venv .venv
.venv/bin/pip install -r environment/requirements.txt
```

Install PARI/GP separately. Use `gp` on PATH or supply `--gp /path/to/gp`.
The selected campaign used Python 3.12.14, python-flint 0.9.0, NumPy 2.2.6,
and PARI/GP 2.17.3, with Arb at 256 bits.

## Regenerate a case or a range

No data archive is required. The exact inputs are in
`inputs/paper_parameters.json`.

```sh
.venv/bin/python scripts/run_from_parameters.py --case-id D1_m4_d-4 --output runs/m4_new
.venv/bin/python scripts/check_experiment.py runs/m4_new
.venv/bin/python scripts/run_campaign.py --min-m 3 --max-m 40 --output runs/pilot_m40
```

Use `--max-m 400` for all 259 groups. A successful case generates new GP
subdivisions, evaluates region (a) and the full left edge with Arb, checks
regions (b),(c), and composes the verified domains. Outputs include frozen
sources, exact inputs, meshes, logs, timings and certificates. Resume the same
campaign command to reuse only already passed cases with unchanged inputs
and sources. To discover new candidates first, follow
[search/README.md](../search/README.md) and supply the exported JSON to
`run_from_parameters.py --config`. A search pass is not a numerical bound.

## Check the completed new-mesh campaign

Obtain `m400_new_mesh_20261111.tar.zst` and its `.sha256` sidecar from the
authors (approximately 727 MiB). The exact digest and size are recorded in
`results/new_mesh_m400_archive.json`. Extract **inside `numerics/`**:

```sh
shasum -a 256 -c m400_new_mesh_20261111.tar.zst.sha256
zstd -dc m400_new_mesh_20261111.tar.zst | tar -xf -
.venv/bin/python scripts/check_campaign.py
```

The checker validates saved inputs, component hashes, stage results, all
finite-block clearances, the full left edge, tail conditions and cap inclusion.
It recomposes the stored component bounds without evaluating the finite sums
again. `--min-m 3 --max-m 40` checks only that range. Use `--runs` for a campaign
in another directory. The archive includes an inventory of all files and
checksums, in `runs/new_mesh_m400/archive_files.json`.

## Historical replay

The earlier `m400_reviewer_bundle_20261103.tar.zst` contains the preceding
242+14 selection re-evaluated on saved meshes. Its SHA-256 is
`b9366aa8de76df96acf5ec112378f336fa4a986ef6e300d21d3326732b88ded3`.
For that archive only, extract inside `numerics/` and use
`check_paper_numerics.py` for saved-record checking or
`replay_frozen_m400.py --all --output runs/legacy_replay` for fresh interval
values on its original subdivisions. These commands retain the historical
256-group worklist; use the new-mesh commands above for current parameters.

All numerical bounds use the paper's analytic estimates and Platt's result.
The global initial strip for D=3/4 remains a mathematical hypothesis.
