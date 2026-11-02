# C0 study-guide refresh, 2 November 2026

## Source and scope

The user supplied the Spanish guide `UPPER_BOUND_ON_THE_L_DIRICHLET_DE_BRUIJN_NEWMANN_CONSTANT-40.pdf` from Downloads. It has four pages, a displayed date of 28 October and PDF creation metadata dated 29 October. The preserved `formalization/lean/review_20261030/guide_before.tex` supplies its earlier study route. That historical source and the supplied PDF were not edited.

The new detailed guide is `formalization/lean/c_0/guide/study-es/main.tex`, with its compiled `main.pdf`. It preserves the same 34-module order and the direct-import table; every local import was checked to precede its consumer in that order. It explains the 30 October proof simplifications, the exact parameter domains, the integral representation of g_m and the concrete Omega_m convolution scope. The English guide was corrected in place and retains three pages.

A substantive documentation correction concerns `LeadingCoefficientBridge`: `manuscriptC0_normalization_from_Lemma47` only restates existence of a local series with constant coefficient one. The actual integral bridge is `manuscriptC0FromV_eq_leadingC0`; `manuscriptC0FromVWithP0_eq_fromV` inserts P0, and `manuscriptC0_v_formula_closedFormula_or_resonant` assembles the original coefficient formula. Both guides now identify these declarations and explain the module namespaces. No Lean definition, statement, hypothesis or proof was changed.

## Checks actually executed

- All 39 proof/configuration entries match the existing `c_0/source-manifest.json`; no hash was updated.
- `lake build` passed, using the existing local Mathlib cache (3648 jobs). Existing style/deprecation warnings remain; the build is not described as warning-free.
- `lake env lean C0/Audit.lean` passed.
- `lake env lean ../auditoria_c_0/review_20261030/AllDeclarations.lean` passed. All 244 expected public declarations were printed, with no missing declaration or axiom outside `propext`, `Classical.choice`, `Quot.sound`.
- Both current TeX guides passed the built-in LaTeX compiler. Local pdfLaTeX also passed twice for export; neither final export had an overfull box or LaTeX warning. The exported pages were rendered and visually reviewed.

The logs and `checks.json` are in this directory. These were local warm-cache builds, not a new-machine installation, a fresh independent dependency audit, a re-proof of manuscript correspondence, or a numerical rerun. No Murphy source was imported, no theorem from that repository was compiled here, and no manuscript was edited. The verification commands made no remote changes; a subsequent user-authorized publication is a separate operation.

## Deliverables

- `formalization/lean/c_0/guide/study-es/main.pdf`: Spanish study guide, six pages; a local delivery copy is in `output/pdf/guia_estudio_c0_actualizada_20261102.pdf`.
- `formalization/lean/c_0/guide/reader-guide.pdf`: corrected English reader guide, three pages; a local delivery copy is in `output/pdf/c0_lean_reader_guide_20261102.pdf`.
- `formalization/lean/c_0/guide/reader-guide.pdf`: updated English package copy; its previous PDF is preserved here as `reader-guide-before.pdf`.

The short manuscript appendix remains unchanged. The documentation refresh does not extend the formalization beyond the coefficient results or verify the numerical tables.
