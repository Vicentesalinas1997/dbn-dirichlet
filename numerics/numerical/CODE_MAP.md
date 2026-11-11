# Programs and mathematical roles

| Task | Entry point | Inputs and outputs |
| --- | --- | --- |
| Discover/refine candidates | search/ | Floating-point parameter search; see search/README.md |
| Generate new subdivisions | mesh_generation/ | PARI/GP source and portable preparation |
| Run from exact parameters | scripts/run_from_parameters.py | New mesh, then Arb evaluation and composition |
| Validate the selected saved records | scripts/check_paper_numerics.py | Final worklist and archived runs; checks hashes, exact parameters, stored coverage and margins |
| Inspect a general-run subset | scripts/check_m400_reproduction.py | One run directory; read-only validation |
| Compare the small pilot | scripts/check_m040_numeric_pilot.py | 26 selected results and successful reference comparisons; called by the main checker |
| Check a new generated-mesh experiment | scripts/check_experiment.py | Saved input, mesh and component integrity; no new evaluation |
| New Arb evaluation | scripts/replay_frozen_m400.py | Frozen sources/configurations/meshes; new certificates and logs under a new directory |
| Shared runner utilities | scripts/reproduction_support.py | Hashing and sequential process execution; no mathematics |
| Region (a), Taylor evaluation, derivatives, errors, geometry | src/verification/ | Maintained Python/Arb kernels; see module names |
| Regions (b), (c) | src/reference_snapshot/05_certify_regions_bc.py | Preserved verifier and two required support modules |
| Exact domain composition | src/verification/composition.py | Interval records plus exact fractions; combined certificate |
| Checker regression tests | tests/test_m400_record_checker.py | Temporary copy of one selected case; rejects altered records |

Python 3.12, python-flint and NumPy are used; versions are pinned in
`environment/requirements.txt`. PARI/GP prepared the subdivision meshes.
It is not needed for the frozen-input replay. Source files are also frozen
inside each archived run, identifying which implementation produced it.
The reader replay imports those snapshots in fresh subprocesses.

## Current campaign entry points

- `scripts/run_campaign.py`: sequential new GP meshes and Arb calculations for
  the retained parameters, with a resumable conductor range.
- `scripts/check_campaign.py`: check the current 259-group saved campaign.
- `scripts/check_experiment.py`: check one new-mesh run, including its component
  records, full left edge, block continuity and domain composition.
- `results/new_mesh_m400.csv`: exact selected inputs, margins and stage times.

The original `check_paper_numerics.py` and replay worklist refer to the
earlier 256-group archived campaign. They remain available for that archive.
