# Lean supplement for the leading coefficient C₀

This self-contained source package contains the 34 proof modules for the coefficient results described in the [English reading guide (PDF)](guide/reader-guide.pdf). The [short appendix (PDF)](supplement/appendix.pdf) is accompanied by a [LaTeX fragment](supplement/appendix.tex) suitable for inclusion in the article; [supplement/main.tex](supplement/main.tex) is its standalone wrapper.

For a module-by-module study route in Spanish, use the [updated study guide (PDF)](guide/study-es/main.pdf) and its [TeX source](guide/study-es/main.tex). It keeps the original 34-module order, explains the proof simplifications of 30 October, and distinguishes the actual coefficient-integral bridge from the shorter normalization theorem. The Lean proof sources and pinned dependencies have not changed in this documentation update.

## Build and read

Install Elan and, optionally, VS Code with the Lean extension. Open this directory, which contains `lakefile.toml`, and run:

```sh
lake exe cache get
lake build
lake env lean C0/Audit.lean
```

`lake build` defaults to `C0`; `lake build C0` is equivalent. The cache command downloads compiled Mathlib dependencies for the pinned revision. It is normally needed once; editing a local proof reuses those dependencies. Do not run `lake update` to reproduce this version.

The package fixes Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, including transitive versions in `lake-manifest.json`. `source-manifest.json` identifies all proof sources and the build configuration. `C0.lean` imports the proof modules; `C0/Audit.lean` prints the axioms of the principal results.

For a single module, after its dependencies have been built, use e.g. `lake env lean C0/FiniteFourier.lean`. In VS Code, follow the guide and inspect each statement and proof goal in Lean Infoview. Development scratch files are excluded from this package.

## Mathematical scope

The formal statements cover the analytic normalization and P₀ = 1, the nonresonant quotient and its continuation at a resonance within a fixed branch, translation, the one-sided branch limits and their jump, and the uniform bound |C₀| < 3.33√m for 3 ≤ m ≤ 400000. The original saddle integral is connected to the contour definition by a proved change of variables.

The conductor and branch indices are natural numbers. The branch formula assumes a positive conductor and a real saddle in the open branch. Translation is stated for nonnegative multiples of the conductor. The explicit jump assumes a positive integer crossing; the lateral bounds include the initial crossing at zero. The character statements allow complex Dirichlet characters and specialize to the real primitive characters of the paper.

The uniform bound uses the defining integral of gₘ; the alternate erf/E₁ evaluation is not formalized. The convolution proofs establish the estimate for the specific majorant Ωₘ, rather than an independently stated theorem for every decreasing majorant. The supplement does not cover the complete heat-flow zero-free criterion or the Arb computations in the numerical tables.

The [current verification record](../auditoria_c_0/review_20261030/report.md) includes the successful build and axiom checks for all 244 public declarations. The checked axioms are only `propext`, `Classical.choice` and `Quot.sound`. The guide explains how to compare the formal definitions and hypotheses with the article.
