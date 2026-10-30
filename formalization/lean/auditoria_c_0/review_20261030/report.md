# Review of the C0 Lean supplement, 30 October 2026

## Evidence

The published Lean sources and pinned configuration were compared with the local review package before editing. All 36 Lean files and both pinned version files matched GitHub; the only package difference was the local README. The baseline `lake build C0` completed successfully (3648 jobs). The reviewed package then passed `lake build` with the corrected C0 default target (3648 jobs). These builds used the local compiled dependency cache, not a new cache download.

`lake env lean C0/Audit.lean` passed. A second check printed axioms for all 244 public theorem/lemma declarations in the 34 proof modules. The only axioms were `propext`, `Classical.choice`, and `Quot.sound`. The source scan found no unfinished proof tokens, local axioms, unsafe declarations or native_decide calls. Every dependency checkout matched its locked revision and had no tracked source modifications. Package proof modules also match the corresponding development modules byte for byte.

## Changes

- Removed an unused `hscaled` proof.
- Factored the repeated power-series-on-ball argument into one private lemma.
- Derived the linear increment limit from the existing Big-O bound.
- Reused analyticity to obtain continuity instead of proving continuity again.
- Changed the package's default Lake target to C0 and removed the absent DirichletHeat library declaration.
- Replaced the reading guide with a concise English version and added a one-page appendix fragment and standalone wrapper.

No existing public theorem statement or hypothesis changed. The private power-series lemma was added only to share an already proved fact. The parameter domains, phase, orientation, resonant derivative convention and lateral jump were compared with the manuscript's coefficient statements while preparing the English correspondence.

## Scope

The final entry points cover P0=1, the coefficient formula for real saddle parameters in nonnegative open branches, its resonant value, translation by nonnegative conductor multiples, one-sided branch limits and their jump, and the concrete integral/logarithmic/3.33 bounds, including lateral values. The explicit jump uses positive integer crossings; the lateral bounds include zero. The character results are stated for complex Dirichlet characters and include the manuscript's real primitive case.

The majorant uses the defining integral of g_m. The alternate erf/E1 evaluation is not formalized. The convolution path proves the required bound for the specific majorant Omega_m; it does not state the arbitrary-majorant lemma in full generality. No audit of the full heat-flow argument or numerical table is claimed. Kernel acceptance and correspondence with the intended mathematical statement remain distinct checks.

## Reproduction

From `formalization/lean/c_0/`:

```sh
lake exe cache get
lake build
lake env lean C0/Audit.lean
lake env lean ../auditoria_c_0/review_20261030/AllDeclarations.lean
```

The last file imports C0 and checks all 244 public declarations. The logs here record those commands. Check current distributed source hashes from `formalization/lean/` with:

```sh
shasum -a 256 -c auditoria_c_0/review_20261030/source_hashes.sha256
```

The original audit files dated 28 October are retained as historical records. Their source hash list describes the earlier package and should not be applied to this revised package.
