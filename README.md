# Dirichlet de Bruijn-Newman computations

Private working archive for the numerical part of the manuscript. This first
snapshot collects the evidence used for conductors 3 <= m <= 400 and caps
D = 1 and D = 3/4. It is an audit checkpoint, not a completed independent
certification or a portable release of the proof programs.

The complete evidence archive is currently local. GitHub stores code, tables,
audit indexes and the documented m=4 and m=7 replays; the rest of the bulk historical
evidence is pending transfer.
See [storage status](docs/storage-status.md).

The repository must remain **private**. Uploading the paper to arXiv does not
change that setting. No GitHub Pages deployment or public release is configured.
No collaborators are invited by this archive's tools.

## Start here

1. Start with [the Spanish quick guide](docs/guia_rapida_es.md), then read
   [audit status](docs/audit-status.md) for what has and has not been checked.
2. Run the lightweight inventory check:

   ```sh
   python3 scripts/check_archive.py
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
- `src/verification/`: maintained AB/C, derivative, geometry and region-(a) modules.
  New integrated runs are separate from preserved historical proof runs.
- `historical/workspace/`: byte-preserved evidence, configurations, GP meshes,
  and producer-source snapshots reached from the retained table. Old absolute
  paths inside these files are retained as historical data.
- `tables/retained_pairs_D1_D34.csv`: current two-cap data selection, retaining
  the original exact parameters and provenance fields.
- `tables/certified_pairs_m400_historical.csv`: original three-cap consolidated
  CSV, kept only for provenance. Historical D = 5/6 rows are not new simulations
  or part of the current two-cap audit.
- `manuscript/`: preserved input snapshot, images and the current working draft
  identified by `current.json`. `Main.tex` remains the original audit snapshot.
- `manifests/files.json`: hashes and a portable origin-to-archive path map.
- `audit/`: per-case provenance, saved-data checks, warnings, and source inventory.
- `cases/`: clearly named exact configurations for individual audited cases.
- `scripts/`: maintained entry points: `check_archive.py`, `reproduce_case.py`,
  `audit_case.py` and `prepare_gp_run.py`. Individual replay currently supports
  m=4 and m=7; GP preparation accepts an explicit admissible case configuration.
  `audit_ab_errors.py` checks AB formulas and their removable limit;
  `audit_c_errors.py` checks the type-C formulas and constants.
- `runs/`: isolated replay inputs, frozen sources, logs and interval outputs.
- `tools/`: internal archive, replay and coverage implementations.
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

## Individual case replays

The selected m=4,d=-4 pair has now been replayed with a preserved producer
manifest. See [the m=4 report](docs/cases/m4.md) and
[the composed m=7 report](docs/cases/m7.md) for commands, coverage and limits.
The general analytic formula audit and the other characters remain open.

## Names and compatibility

Use the named commands in `scripts/` for the audited workflow. Historical
folder names and numbered source filenames remain only where needed to preserve
provenance and existing imports. They are not the interface for new work.
The quick guide states which stages have a maintained entry point and which
still require auditing before migration.


## Preparing new GP runs

Use `scripts/prepare_gp_run.py` rather than editing the frozen program's
output path. See [the GP guide](docs/gp-workflow-es.md). The working copy
changes only paths and execution switches. New GP load checks for m=4 and
m=7 passed with PARI/GP 2.17.4; full mesh reconstruction was not repeated
in those checks. See [the remaining work](docs/repository-roadmap.md) before
interpreting a new candidate as certified.


## Working manuscript and AB/C formula audits

The current working TeX is identified by `manuscript/current.json`; see
[the AB audit](docs/formula-audit-ab.md) and
[the C audit](docs/formula-audit-c.md).
The original `Main.tex` is preserved byte-for-byte. The new draft clarifies
endpoint rules, the removable limit and the conservative GP bounds, without
changing tables or certificates. The maintained AB/C kernels are checked and are used by the separate
integrated region-(a) verifier. Historical full proof programs remain unchanged.


The type-C audit separates the pointwise bound, the uniform ordinate envelope
and the whole-time-cell bound. The original source choices for C0 are retained
and documented: logarithmic in region (a), coarser 3.33*sqrt(m) in (b),(c).
No full proof run or parameter search was repeated in this formula audit.

## Public-facing numerical section

Section 7 now presents the mathematical verification and numerical results
without script names, commands or file formats. Operational details remain in
[the private implementation note](docs/numerical-implementation-private.md).
Tables, figures, parameters and mathematical audit status are unchanged.

## Derivatives and interpolation audit

The fixed-M derivative calculation, corner bounds, boundary speeds and spatial
interpolation have been reviewed. See [the derivative audit](docs/formula-audit-derivatives.md)
and run `.venv/bin/python scripts/audit_derivatives.py` for the recorded checks.
All 255 linked retained configurations have constant natural M on their boxes:
253 use 3989 and two use 3988. This is geometry, not a replay of every proof.
The maintained integer-boundary guards are now used by the separate region-(a)
verifier. Historical full verifiers remain unchanged. Variable-M coverage has
focused geometry tests; a fresh L-function proof run with changing M is still pending.

## Integrated region-(a) workflow

Use `scripts/run_integrated_case.py` for the new m=4 and composed d=-7
workflow. It freezes exact inputs and sources, runs the maintained region-(a)
and full-left-edge verifier, recomputes (b),(c) using the preserved source,
and checks component coverage. See [the integration guide](docs/integrated-verifier-es.md).
The historical replay command remains available for its original purpose.

## Uniform Stirling and Dirichlet terms

The uniform horizontal Stirling bound and the Dirichlet-term approximation
proof have been reviewed without changing the current manuscript or numerical
parameters. See [the local analytic audit](docs/formula-audit-stirling-rtn.md).
The integral remainder and its coefficient/contour inputs are reviewed in
the separate audit below. The auxiliary script records control points; it does not
execute zero-free regions or replace the analytic argument.

## Integral remainder and heat integration

The saddle decomposition, coefficient bounds, C0 formula and majorants,
RS_J bound and full heat-remainder proof have been reviewed against the
local Polymath and Arias de Reyna PDFs. See
[the analytic audit](docs/formula-audit-integral-remainder.md).
The only manuscript change makes sigma in R explicit in prop:RtN_decomp;
constants, numerical programs and saved certificates are unchanged.
The auxiliary script passed 174 controls at 256 bits. The published
auxiliary line estimates are cited, not newly certified by those samples.
Historical provenance/reuse chains and the other mathematical sections
remain separate audit tasks.
