# Numerical code and calculations through conductor 400

Run commands from **`numerics/`**. Start with [Appendix B of the supplement](../supplements/main.pdf), then read [WORKFLOW.md](WORKFLOW.md) and the [program map](numerical/CODE_MAP.md).

The current inputs contain 242 D=1 groups and 17 distinct D=3/4 variants.
All 259 selected groups completed new PARI/GP mesh generation, Arb checks at
256 bits, and domain composition. The [results](results/README.md) give exact
parameters, stored margins, source checksums and stage timings. The appendix
has 242 character rows, each comparing two initial strips.

To calculate one case without a data archive:

```sh
python3.12 -m venv .venv
.venv/bin/pip install -r environment/requirements.txt
# Install PARI/GP separately; its executable must be named gp or supplied with --gp.
.venv/bin/python scripts/run_from_parameters.py --case-id D1_m4_d-4 --output runs/m4_new
.venv/bin/python scripts/check_experiment.py runs/m4_new
```

For a whole range, with new meshes and sequential interval calculations:

```sh
.venv/bin/python scripts/run_campaign.py --min-m 3 --max-m 40 --output runs/pilot_m40
```

Use `--max-m 400` for the complete campaign. Repeating the same command
resumes already passed cases after checking their inputs and records.
Create a file named `STOP` in the campaign directory to stop between cases;
remove it to resume. A failed calculation is preserved and reported as an
error; it is never counted as passed. Move a failed case directory aside
before retrying it. The stage logs and timings remain in each case directory.

The [installation and archive instructions](numerical/README.md) explain
how to inspect the completed campaign. `check_campaign.py` checks saved
records and coverage; it does not repeat interval function evaluations.
The [search directory](search/README.md) documents candidate discovery.
The search is heuristic and need not reproduce a particular retained pair.

The earlier 256-group replay archive and `results/verified_pairs.csv` are
historical evidence for the preceding parameter selection. They are not the
current campaign. The Lean coefficient package is separate; the numerical
bounds use the analytic estimates and Platt's verification cited in the
paper. D=3/4 results retain the global initial-strip hypothesis.
