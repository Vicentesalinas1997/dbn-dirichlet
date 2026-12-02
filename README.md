# Supplementary proofs and computations

Start with [the two-page supplement](supplements/main.pdf), accompanying the
paper on upper bounds for Dirichlet de Bruijn–Newman constants. Its Appendix A
explains the Lean correspondence; Appendix B explains numerical reproduction.
The paper submitted to the *Journal of Number Theory* on 2 December 2026 is
[arXiv v2](https://arxiv.org/abs/2610.27343v2). The Overleaf `Main.tex`
export saved that day is byte-for-byte identical to the arXiv source. Its
SHA-256 and the version used for this material are given in the
[manuscript reference](supplements/manuscript-reference.json). The
[supplement TeX source](supplements/main.tex) is self-contained.

| Read this part | Go to | What to do |
| --- | --- | --- |
| Leading coefficient C₀ | [Lean package](lean/README.md) | Build once, then inspect the six entry modules and their imports |
| Numerical table through m = 400 | [Numerical instructions](numerics/README.md) | Follow candidate search, GP mesh generation and Arb checks; or replay the archived cases |
| Which code does what | [Code map](numerics/numerical/CODE_MAP.md) | Match each stage to its program |

All 34 Lean proof modules are needed; six are the main mathematical entry
points. The current numerical selection contains 259 successful parameter groups,
covering 242 D=1 choices and 17 distinct D=3/4 variants. All used newly
generated meshes and interval checks; exploratory failures are not included. The large data archive is distributed separately
with its checksum; replaying the original subdivisions requires that archive. Generating new
subdivisions from the retained parameters does not. The complete data archive is currently obtained from the authors.

The coefficient formalization does not verify the entire heat-flow criterion
or the numerical tables. The numerical computations depend on the analytic
estimates and Platt's verification cited in the paper. Conclusions for D=3/4
retain the global initial-strip hypothesis.

This is the public reader edition of the supplementary material. The
numerical [results table](numerics/results/README.md) is included here.
The full frozen-input archive is supplied separately by the authors, with
its checksum. A permanent data download location and a project-wide software
licence have not yet been assigned. Dependencies retain their own licences.

The two main packages are `lean/` and `numerics/`. The shared two-page
supplement is in `supplements/`. Enter the corresponding package directory
before running its commands.
