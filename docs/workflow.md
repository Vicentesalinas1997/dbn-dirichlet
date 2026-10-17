# Workflow and audit sequence

The numerical workflow separates parameter search, mesh construction, interval
verification, and presentation. A heuristic or sampled graph never substitutes
for a certificate.

## Numerical stages

1. **Choose the character and barrier.** Enumerate fundamental discriminants,
   keep each (m,d) separately, select an Euler-product candidate X, and retain
   X as exact decimal input. Maximization is a heuristic, not a proof step.
2. **Screen parameter pairs.** Store rational t0,y0 and the chosen cap. Reject
   failed algebraic constraints. Passing screening is not certification.
3. **Construct GP meshes.** Export the exact configuration and run the GP
   program. `scripts/prepare_gp_run.py` now prepares the isolated working copy.
   GP values guide meshes and diagnostics.
4. **Verify region (a) with Arb/Acb.** Recompute boundary values, Taylor errors,
   winding enclosures and whole time-cell margins. Include the separate full
   left-edge check needed by region (b). Handle every active M stripe.
5. **Verify regions (b),(c).** Check finite-block edges and analytic tail
   inequalities using the same exact tuple. Record the Euler prime set and M1.
6. **Combine or restrict certificates.** Record all parents and the precise
   domain inclusion. A smaller-cap certificate does not automatically extend
   to a larger cap. The composed d=-7 case has now passed its explicit inclusion check; see its case report.
7. **Generate tables and figures.** Use identified saved outputs. Label sampled
   minima and floating-point diagnostics as such; report certified margins
   separately.

## Audit steps

- Step 1 (this checkpoint): immutable inventory, exact saved-table arithmetic,
  saved flags/margins, explicit file links and existing producer-source hashes.
- Step 2: resolve producer provenance for the earlier cases; audit the d=-7
  parent and its b/c child separately, including exact X and full domains.
- Step 3: match the frozen formulas to manuscript sections 5--7. The AB
  derivation/correspondence step is documented in `formula-audit-ab.md`,
  the type-C step in `formula-audit-c.md`, and derivatives/interpolation in
  `formula-audit-derivatives.md`. Upstream lemmas remain open. In particular,
  document the C0 majorant, temporal endpoint choices, local/global derivatives,
  M changes, winding argument arithmetic, and full left edge.
- Step 4: build portable one-case commands and pin the necessary environment.
  The m=4 and composed m=7 replays are now complete. A cap-specific case such
  as d=365 and a case attaining the uniform bound remain planned; do not
  describe those planned replays as completed.
- Step 5: prepare a frozen review release after the provenance and formula
  checks. Additional optimization or conductor extension is outside this audit.

The historical programs retain their filenames and imports in this checkpoint.
Moving numerical functions between modules before checking their provenance
would make it harder to identify the implementation behind a saved result.
The maintained entry points in `scripts/` now expose the individual m=4 and
m=7 replays without changing archived originals. See `guia_rapida_es.md`.
Parameter searches and plot production have not yet been migrated to this
interface; they remain a later audit step.

## Integrated verifier

The separately maintained `certify_region_a.py` now applies the reviewed
AB/C and derivative kernels, certified stripe enumeration and mathematical
endpoint anchors. `run_integrated_case.py` freezes a documented case, executes
that verifier and the preserved b/c program, and validates the composition.
See `integrated-verifier-es.md`. Historical replay programs are unchanged;
the presence of a new entry point does not recertify the full table.
