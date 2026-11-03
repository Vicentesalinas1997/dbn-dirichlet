# Numerical code and selected experiments

Run numerical commands from **this directory (`numerics/`)**.

1. Read [the full computational workflow](WORKFLOW.md).
2. Read [Appendix B of the supplement](../supplements/main.pdf).
3. Follow [installation and execution instructions](numerical/README.md).
4. Consult the [program map](numerical/CODE_MAP.md) while reading the sources.

`scripts/` contains reader entry points; `src/` contains evaluation and
verification modules; `numerical/manifests/` identifies the selected cases;
`tables/` contains the parameters. After extraction, `runs/` contains selected
frozen inputs and records. Extract the data archive here, not at the parent
repository root. The source paths inside each numerical package are preserved.

Checking stored records and repeating interval evaluations are separate
commands. Start with m4, then m7 (composition), then the d=-111 variant
(cap restriction). A full sequential replay is available via `--all`.

The [results table](results/README.md) can be read without downloading the
full archive. It includes all 256 selected parameter groups and margins.

For a fresh calculation without archived meshes, use
`scripts/run_from_parameters.py`; [WORKFLOW.md](WORKFLOW.md) gives the order
from search to GP mesh generation, Arb evaluation and final record checking.
