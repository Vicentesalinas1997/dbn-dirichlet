# Selected numerical results

`verified_pairs.csv` reports the 242 reference parameter choices and 14
variants used in the paper, including exact parameters, covered caps, stored
interval margins, finite-block counts and source-certificate checksums.
The entries were extracted from the selected successful records and checked
against the worklist. This table is a report of those computations, not a
new interval evaluation or a replacement for the complete data archive.

The original campaign re-evaluated all 256 groups with Arb at 256 bits.
The corrected saved-record checker passed for all groups. Eight integrity
regression tests passed. Three subsequent fresh local portability checks
(m4, m7 and the d=-111 variant) passed; they do not constitute independent
replication of the whole campaign. The paper's analytic estimates and the
D=3/4 initial-strip hypothesis remain mathematical inputs.

For complete certificates, source snapshots, configurations, subdivision
meshes and logs, obtain the separate archive described in
[the instructions](../numerical/README.md). Its SHA-256 is
`b9366aa8de76df96acf5ec112378f336fa4a986ef6e300d21d3326732b88ded3`.

The [new-mesh m4 integration record](new_mesh_m4.json) documents regeneration
with PARI/GP followed by Arb at 256 bits. It gives the same bound 13/50, using
381 newly generated time intervals. It does not replace the original campaign
records or claim that every mesh has been regenerated.
