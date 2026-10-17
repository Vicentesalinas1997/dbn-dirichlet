# Audit status

## Completed readback

- 484 current rows, 242 real primitive characters, 222 conductors.
- 391 rows report passed results, referencing 256 distinct retained certificate files.
- Exact rational checks of lambda=t0+y0^2/2, D admissibility, strip fallback,
  and the Platt search window.
- 255 distinct local configurations match the exact certificate tuple;
  the additional retained certificate is composed, with separate parents.
- 1122065 saved rows read in 768 linked CSVs: saved positive margin fields,
  winding enclosures isolating zero where recorded, and M-block adjacency
  where the relevant columns are present. This is not a complete geometric
  coverage audit or a recomputation of function values.
- 3 producer manifests, ten declared source files each;
  every declared hash matches its archived source copy. This does not by itself
  establish that the historical process executed that exact copy.
- 2513 immutable copied files with SHA-256 records; no missing explicit
  evidence links or failed checks encountered by this inventory.

## Open provenance work

200 passed table rows, referencing 126 distinct certificate files,
have no producer manifest linked by this inventory. They involve
122 characters. This means provenance is not established here,
not that the numerical results have been disproved. Do not substitute the
current source snapshot for an unidentified historical producer.

The d=-7 composition was identified at checkpoint 1. Checkpoint 3 below
records its completed fresh replay and explicit inclusion audit.

## Known code issues not changed in this checkpoint

- `01_select_all_X.py` and `05_plot_diagnostics.py` still choose the Platt
  coefficient using character parity. The theorem uses modulus parity.
  For m<=400, h_m=10^8/m either way, so current selected heights are unchanged.
  Correct this in maintained code before extending the range.
- Verifier docstrings and old READMEs contain historical wording; review
  them when preparing the maintained user interface.
- Region (a) and regions (b),(c) use different admissible C0 majorants.
  Their correspondence with each frozen implementation remains to be audited.

## Not performed

At checkpoint 1, no GP or Arb proof run was replayed. The analytic correctness of the verifier
formulas, time/space coverage, dependencies and all reuse chains has not been
fully audited. The current files are an audit checkpoint, not a release
claiming complete certification.

The full table is a finite search record. Rows without an improving candidate
do not establish impossibility. D<1 conclusions require the global strip
hypothesis in the manuscript.

## Checkpoint 2: one-case replay

The m=4,d=-4 retained pair was replayed successfully in a separate folder
using pre-recorded source and input hashes. Both interval stages passed.
See [the case report](cases/m4.md). Historical producer identity remains
unreconstructed; the new run supplies its own documented provenance.
At checkpoint 2, no other case had been replayed; the general analytic formula
audit remains open.
The earlier "Not performed" section describes checkpoint 1 only.


## Checkpoint 3: composed d=-7 replay and clear entry points

The fixed-box parent region (a), the candidate full left edge, and candidate
regions (b),(c) passed fresh sequential runs. A separate exact-domain audit
checked q=28097/50000<9/16, time-cell coverage, fixed M=3989, the full left
edge and 53 consecutive finite M blocks up to M1=185906. See
[the case report](cases/m7.md). The old relative left-edge link, its CSV and
the child configuration were explicitly preserved, supplementing checkpoint 1.
The completed case index now contains four cap rows for two characters:
m=4,d=-4 and m=7,d=-7, each with D=1 and D=3/4 by restriction/inclusion.
Smaller-strip hypotheses remain external assumptions.

The `scripts/` entry points and `docs/guia_rapida_es.md` are the maintained
user interface. A project-local `.venv` was prepared with pinned dependencies.
Frozen numerical sources retain their historical names for traceability.
No mathematical formulas in those files, manuscript content, or historical
table entries were modified in this step.


## Checkpoint 4: GP preparation

`prepare_gp_run.py` creates isolated GP inputs, preserves the reference and
records hashes. Only the output root and four run switches change; load-only
checks are appended in the short check mode. Restoring those documented edits
recovered the exact original source in the m=4 and m=7 checks. Both loaded
successfully in PARI/GP 2.17.4. No full GP mesh run or optional heat-integral
scan was executed in this step. The new-candidate GP-to-Arb command chain,
formula audit, search/figure migration and bulk evidence upload remain open.


## Checkpoint 5: AB formula correspondence

The derivation and x/y/t monotonicity of the closed AB majorant were checked
from the preceding manuscript estimates. The finite-sum x/y monotonicity and
stripe corner bounds were checked separately; no time monotonicity of that
finite sum is assumed. GP uses conservative D=1 and H_n=1 replacements;
Arb uses the selected cap and actual H_n corner bounds.

The original closed Arb expression is nonfinite at t=0,y=1 because it divides
by theta=0. The maintained standalone AB kernel evaluates the continuous
limit. It passed 22 correspondence, elementary-limit and diagnostic GP
checks. This endpoint is not used by the documented m=4 and m=7 proof calls.
Historical verifiers and certificates were not modified, and the new kernels
have not yet been substituted into the complete proof programs.

The working manuscript `Main_error_bounds_AB.tex` now matches these distinctions.
Seven local text changes leave the tables, figures and labels unchanged.
Three LaTeX passes succeeded without undefined references; changed PDF pages
were inspected. See `docs/formula-audit-ab.md` for scope and remaining work:
the upstream lemmas, e_C, derivative estimates and other proof dependencies
are not all independently audited by this step.


## Checkpoint 6: type-C formula correspondence

The two sigma contributions, their leading terms and S(y) combine consistently.
The M0/Mt prefactor cancellation and the x/y/t monotonicities were checked.
An exact inequality mT'/(2pi)>=360/pi>81 replaces a rounded threshold in the
working manuscript. The uniform-in-ordinate envelope is distinguished from
its pointwise counterpart; the earliest-time/lowest-ordinate rule is explicit.

Both documented verifier implementations use valid C0 choices: the logarithmic
bound for (a) and the uniform 3.33*sqrt(m) bound for (b),(c). Scalar checks
support the manuscript's analytic proof of that constant over 3<=m<=400000.
The maintained kernels passed 214 formula, constant, correspondence and
control-point checks. These are not a replacement for continuous-domain
arguments or full zero-free-region certification.

The current draft is `Main_error_bounds_ABC.tex`, retaining the AB changes
and adding six local C-related changes. No tables, figures, labels or
historical proof outputs were changed. Upstream contour/coefficient/Stirling
inputs, derivative estimates and broader certificate provenance remain open.
The new kernels have not been silently integrated into historical verifiers.


## Checkpoint 7: public-facing numerical presentation

Section 7 now presents the verification method and results without script
names, commands or file formats. Operational details remain in private
documentation. This editorial change preserved tables, figures, exact
parameters and historical certificates; it did not close mathematical audits.

## Checkpoint 8: derivatives and interpolation

The fixed-M derivative formulas, positive box majorants, bilinear corner rule,
full-stripe spatial bound, cell-local time derivatives and both moving
vertical speeds were checked. The half-segment disk argument justifies the
polygon homotopy. The lemma now states its exact fixed-truncation domain.
The maintained kernel and audit passed 356 checks, including independent Acb
series differentiation, local interval boxes, full M=3989 finite sums, GP/Arb
correspondence and selected cells from the two documented replays.

All 255 distinct linked retained configurations have a rigorous constant-M
separation on their enclosing boxes: 253 use 3989 and two d=-395
configurations use 3988. No new zero-free verification follows from this
geometry-only check. A synthetic real-character example exercises multiple
M stripes and an interior active-time endpoint, without claiming nonvanishing.

The historical general enumeration uses floating-point candidate indices and
tiny-duration tolerances; printed irrational endpoints also need careful
coverage. New interval helpers reject ambiguous integer decisions or
undecidable stripe durations. They are not yet integrated into the frozen
full verifiers. This limitation matters before claiming arbitrary future
variable-M coverage; it does not undo the checked fixed-M separations.

The current manuscript is identified by `manuscript/current.json` and is
`Main_derivatives_interpolation.tex`. No numerical parameter, table, figure
or historical proof source was changed. Upstream analytic inputs, complete
certificate provenance/composition audits and the clean reviewer package
remain open. See `docs/formula-audit-derivatives.md` for the precise scope.


## Checkpoint 9: maintained region-(a) integration and fresh runs

The separate maintained verifier now imports the reviewed AB, C and derivative
kernels, enumerates every positive-width stripe with Arb, reconstructs the
mathematical endpoint anchors and recomputes the boundary values and winding
intervals. It does not use GP function values or GP derivative/error bounds.
The full left edge is independently verified for the b/c input.

Fresh sequential runs for m=4,d=-4 and the composed d=-7 case passed (a),
the full left edge and (b),(c). The latter two regions still run the preserved
source, with actual 256-bit precision recorded. Exact tuple, block adjacency,
parent inclusion and source-hash checks precede the combined certificates.
The retained lambda pairs remain 0.26 and 0.28097; both cover the numerical
requirements for caps 1 and 3/4, the latter conditional on the initial strip.

Thirty targeted integration controls exercised missing stripes, a positive
1e-50 time stripe, collapsed endpoint identities, winding rejection and
inconclusive integer decisions. No fresh L-function proof with changing M
was run; no other historical table row was recertified. Historical sources,
certificates, figures and tables remain unchanged. The current manuscript
also remains byte-identical because its latest derivative/interpolation
text already describes these rules.

See `docs/integrated-verifier-es.md` and
`audit/integration/region_a_20261017/replays.json`. Upstream Riemann--Siegel,
contour/coefficient and Stirling inputs, the remaining provenance/reuse
chains and the complete private reviewer package remain open.


## Checkpoint 10: uniform Stirling and Dirichlet-term proof audit

The current uniform Stirling statement, its reflection argument, the bound
on alpha_L', and the complete proof of lem:rtn_estimate were reviewed.
The Dirichlet-term contour shift is justified on a closed horizontal strip
away from the real poles. The Taylor prefactor and Gaussian majorant give
the printed error with T>2 and 0<t<=1/2. The numerator constant 1/2 is a
valid conservative replacement of the direct Stirling contribution 1/6.

No manuscript correction, certificate change or numerical parameter change
is required by this audit. The manuscript remains byte-identical. The
comparison uses Lemma 5.1 and Proposition 6.1 of the local Polymath PDF;
the right-half-plane remainder bound was also checked against DLMF 5.11.11.
The reflection term explains why a modulus-only bound should not be used
uniformly on the full left half-plane. The current manuscript already
handles that issue correctly; the private audit note records the detail.

The auxiliary scalar/Acb script passed 113 controls at 256 bits. They are
control points supporting the written continuous-domain argument, not a
proof by sampling and not new zero-free-region runs. See
`docs/formula-audit-stirling-rtn.md` and `audit/formulas/stirling_rtn/checks.json`.

The coefficient/contour estimates, the RS_J bounds and their heat integration
into prop:RtN_rigorous remain open. This checkpoint does not close those
inputs or the remaining historical certificate provenance/reuse chains.

## Checkpoint 11: integral remainder and heat integration

The saddle decomposition prop:RtN_decomp, thm:Cjk_bound, the leading
coefficient formula and its majorants, thm:RSJk_bound and the complete
proof of prop:RtN_rigorous have been reviewed. The two Gaussian moments,
the contour deformations, the real negative-sigma exponent and the
negative-real-part tail support the printed constants and domains.
This supersedes the corresponding pending items at checkpoint 10.

The only TeX correction states sigma in R and T>0 explicitly in
prop:RtN_decomp, avoiding a positive-sigma restriction at a step later
integrated over all real parts. The source was edited in the existing
open file; no replacement manuscript or PDF was created. No constants,
numerical parameters, verifier sources, tables or certificates changed.

The reference comparison uses the local Polymath PDF (Propositions
6.2--6.3) and Arias de Reyna (2011, Theorems 4.1--4.2). The four
auxiliary bounds on Arias de Reyna's line are used as published estimates;
the audit does not claim a new interval certification of their global
extrema or integral. Tyagi, arXiv:2203.02509v2, equations (24)--(30),
independently supplies the exact Siegel kernel and phase normalization
used here. The original 1943 Siegel text was not accessible in full;
its exact page/equation locator remains bibliographic follow-up.

The auxiliary script passed 174 controls at 256 bits. This is support
for the written analytic review, not a proof of uniformity by sampling
and not a new run of zero-free regions. See
`docs/formula-audit-integral-remainder.md` and
`audit/formulas/integral_remainder/review.json`.

The required built-in compiler was called on the saved open source. It
stopped because its standalone environment could not find setup.tex,
which exists next to the manuscript. Compilation was not confirmed and
no shell workaround, replacement document or separate PDF was generated.

Remaining work includes historical producer/reuse chains, a fresh
full L-function run with changing M, the complete private reviewer
package, and the separate mathematical review of the other sections.
