# Audit status: checkpoint 1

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

The d=-7 composition is identified but its complete inclusion argument is
reserved for the next audit step. Its fixed-box parent and newer b/c child
were copied as separate evidence.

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

No GP or Arb proof run was replayed. The analytic correctness of the verifier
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
No other case was replayed, and the general analytic formula audit is open.
The earlier "Not performed" section describes checkpoint 1 only.
