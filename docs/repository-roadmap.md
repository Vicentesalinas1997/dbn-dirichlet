# What is ready and what remains

The private repository is already useful as a documented working archive.
It is not yet a complete review package or a fully maintained numerical suite.

## Ready now

- Frozen GP/Python reference programs and exact current tables.
- An indexed local evidence archive with hashes; the complete bulk archive
  is not yet uploaded to GitHub.
- Documented individual interval replays and coverage audits for m=4,d=-4
  and the composed m=7,d=-7 case. A separate integrated region-(a) workflow
  now uses the reviewed kernels; see `integrated-verifier-es.md`.
- A project-local Python environment, pinned dependencies and clearly named
  entry points for preparation, replay, coverage and archive integrity.
- GP preparation from an exact case JSON into an isolated new run folder.
  This changes paths and run switches only; it does not change numerical
  functions. The load check does not execute a full GP mesh calculation.

## Minimum for continuing numerical improvements

1. **Check the error formulas against the manuscript.** Match e_A+e_B,
   e_C, the C0 majorants, derivative bounds and temporal endpoint choices.
   The AB and C correspondence steps are documented in `formula-audit-ab.md`
   and `formula-audit-c.md`. The derivative and interpolation step is in
   `formula-audit-derivatives.md`; upstream dependencies remain open. Record when a program uses
   a valid coarser bound rather than the printed pointwise expression. Do not
   optimize those bounds before documenting this.
2. **Expose one complete new-candidate workflow.** From one exact configuration:
   prepare GP, construct meshes, verify (a) and the full left edge, verify
   (b),(c), check coverage, and report the candidate. Use explicit completion
   states, separate directories and saved sources. The current individual
   replay entry point intentionally accepts only the two audited cases.
3. **Migrate the search and figures.** Give them maintained descriptive entry
   points, remove dependence on mutable global output files, keep each
   discriminant separate and retain D=1,D=3/4 in new runs. Correct the known
   modulus-parity height choice in maintained code, leaving frozen originals.
4. **Exercise representative cases.** Include a genuinely cap-specific case,
   both discriminants for a shared conductor, and an actual change of M.
   All current linked configurations have fixed M. A geometric variable-M
   test has been added, but a one-M proof replay does not establish every
   variable-M edge case. The separate maintained verifier now integrates the integer-boundary guards
   and reconstructs endpoints. A fresh L-function run with changing M and
   additional representative cases are still required before a general release.

These steps give a sound working basis for searching better parameters. New
searches need not wait for every historical case to be replayed, but failed
screens, sampled diagnostics and interval certificates must remain distinct.

## Additional work before a reviewer package

5. Transfer the remaining evidence needed by the manuscript tables to the
   private remote and verify its hashes. A fresh clone must contain everything
   needed for the claims that the release advertises.
6. Resolve missing producer provenance, or replace it with newly recorded
   replays. Validate all reuse/composition links and compare tables to the
   exact outputs. Selected successful replays do not certify all 484 rows.
7. Generate manuscript figures and tables through the maintained workflow,
   record the environment, and freeze a private review version. Test documented
   commands in a clean clone. Invite reviewers only at the author's request.

No public release or change of repository visibility is part of this plan.
