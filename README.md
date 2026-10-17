# Dirichlet de Bruijn-Newman computations

Private working archive for the numerical part of the manuscript. This first
snapshot collects the evidence used for conductors 3 <= m <= 400 and caps
D = 1 and D = 3/4. It is an audit checkpoint, not a completed independent
certification or a portable release of the proof programs.

The complete evidence archive is currently local. GitHub stores code, tables,
audit indexes and the documented m=4 replay; the rest of the bulk historical
evidence is pending transfer.
See [storage status](docs/storage-status.md).

The repository must remain **private**. Uploading the paper to arXiv does not
change that setting. No GitHub Pages deployment or public release is configured.
No collaborators are invited by this archive's tools.

## Start here

1. Read [audit status](docs/audit-status.md) for what has and has not been checked.
2. Run the lightweight inventory check:

   ```sh
   python3 tools/verify_inventory.py
   ```

   This needs only the Python standard library and works without the original
   author's directory. It reads saved results; it does not run a proof verifier.
3. Use [the program map](docs/program-map.md) to locate each stage.
4. Follow [the workflow and next audit steps](docs/workflow.md) before replaying
   any historical run. Do not invoke the old batch scripts indiscriminately.

## Layout

- `src/reference_snapshot/`: unchanged current GP/Python sources, one file per
  program. Current sources are not automatically assumed to be the historical
  sources that produced every certificate.
- `historical/workspace/`: byte-preserved evidence, configurations, GP meshes,
  and producer-source snapshots reached from the retained table. Old absolute
  paths inside these files are retained as historical data.
- `tables/retained_pairs_D1_D34.csv`: current two-cap data selection, retaining
  the original exact parameters and provenance fields.
- `tables/certified_pairs_m400_historical.csv`: original three-cap consolidated
  CSV, kept only for provenance. Historical D = 5/6 rows are not new simulations
  or part of the current two-cap audit.
- `manuscript/`: exact current manuscript snapshot and its images.
- `manifests/files.json`: hashes and a portable origin-to-archive path map.
- `audit/`: per-case provenance, saved-data checks, warnings, and source inventory.
- `tools/`: archive collection and dependency-free integrity checks.
- `environment/`: observed environment information, explicitly distinguished
  from the environments of past runs.

Do not edit archived evidence or its original source copies. Future code fixes
belong in a separate maintained implementation, with new run identifiers and
new output directories. A passed inventory check is not a proof of the interval
algorithms. Missing historical provenance must remain visible until resolved.

## Access

The intended audience is the authors and, when explicitly arranged, journal
reviewers. The author controls access. See [privacy and access](docs/privacy.md).
No public code availability or software license grant is asserted here.

## First case replay

The selected m=4,d=-4 pair has now been replayed with a preserved producer
manifest. See [the case report](docs/cases/m4.md) for the command, coverage
and limits. This does not change the status of the remaining characters.
