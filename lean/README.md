# Lean: the leading coefficient C₀

The supplement maps six main entry modules to the paper results. Their complete
local dependency closure contains 34 proof modules, all in `C0/`. From here:

```sh
lake exe cache get
lake build
lake env lean C0/Audit.lean
```

The pinned toolchain and Mathlib revision must be retained. Read the statement,
definitions and hypotheses in Lean, and compare them with Appendix A of
[the supplement](../supplements/main.pdf). `C0.lean` imports the proof
modules; `source-manifest.json` records their hashes. The natural branch
indices cover the Riemann–Siegel application. The supplement states the exact
coverage limits. Compilation is distinct from correspondence with the paper.

| Result | Entry module |
| --- | --- |
| P₀ = 1 and analytic normalization | C0/Lemma47AnalyticExtension.lean |
| Quotient, interior resonance, translation | C0/Proposition48Complete.lean |
| Lateral limits and jump | C0/UnitBranchJump.lean |
| Original integral and change of variables | C0/LeadingCoefficientBridge.lean |
| Integral and logarithmic bounds | C0/UniformC0Contour.lean |
| 3.33 and lateral bounds | C0/UniformC0Numerical.lean |

`lake build` checks all 34 modules; no file needs to be run by hand first.
The axiom command is optional inspection, not an extra proof dependency.
