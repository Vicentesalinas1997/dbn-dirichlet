# PARI/GP mesh generation

`region_a.gp` contains the fast Taylor evaluation, left-edge sampling, spatial
subdivisions, fixed-M stripes, time stepping and polygon diagnostics.
`prepare.py` instantiates it in a new directory from an exact JSON config.
The mathematical routines are retained from the research implementation;
local paths and stack setup have been made portable. Stack limits are set
before loading the GP file, avoiding a mid-file stack reset.

The barrier moving in time and position is **region (a)** in the numerical
section; it corresponds to the third condition of the zero-free criterion.
The far tail called region (c) is checked at fixed time by Python/Arb.

The normal entry point is `scripts/run_from_parameters.py`, which calls
`prepare.py`, GP and the interval verifiers in sequence. Install PARI/GP and
put `gp` on PATH, or supply `--gp /absolute/path/to/gp`. The local integration
test used PARI/GP 2.17.2. The frozen historical campaign may record other
versions. The interpreter is an external dependency, not bundled here.

From `numerics/`, a short interpreter/configuration test is:

```sh
.venv/bin/python scripts/run_from_parameters.py --case-id D1_m4_d-4 --check-gp-only --output runs/gp_load_m4
```

The successful status is `passed_gp_load_check_only`: no mesh or numerical
bound has been established. Without that flag the runner generates new
meshes, re-evaluates region (a) and the full left edge with Arb, checks regions
(b),(c), and composes the exact domains. GP sample values are never used as
interval enclosures. All output directories must be new.
