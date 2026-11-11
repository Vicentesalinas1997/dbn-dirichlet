# Current numerical results

`new_mesh_m400.csv` lists the 259 selected successful calculations for the
current manuscript: 242 D=1 groups and 17 distinct D=3/4 variants. The table
contains exact parameters, covered caps, stored interval margins, finite
block counts, stage times and combined-certificate SHA-256 hashes.
`new_mesh_m400_index.json` identifies the selected certificates, and
`new_mesh_m400_summary.json` records the totals and scope.

All selected groups generated new PARI/GP subdivisions and passed the Arb
checks for region (a), the full left edge, regions (b),(c), and composition
at 256 bits. The subsequent review checked all 259 saved records, including
component/input hashes, contiguous block coverage, tail conditions and cap
inclusion. This review did not repeat interval function evaluations.

The 242 appendix rows agree with exact rational arithmetic. For D=3/4,
152 bounds are below 9/32: 135 reuse D=1 parameters and 17 use distinct
verified pairs. The remaining 90 use the initial-strip bound. The global
initial strip remains a hypothesis for these D=3/4 conclusions.

Selected successful stages total 96,839.237 seconds (26.90 hours):
62,331.697 s for GP mesh generation, 22,792.934 s for region (a) and the full
left edge, 11,579.754 s for regions (b),(c), and 134.852 s for composition.
The median group total is 315.409 s. These are accumulated stage times,
not elapsed time for an uninterrupted run. Search, failed attempts, pauses
and this record review are excluded. Memory sampling measures individual
stage processes, not total machine memory.

Full frozen sources, meshes, logs and certificates are in the separate
archive described in `new_mesh_m400_archive.json`. Obtain it from the
authors and follow [the extraction instructions](../numerical/README.md).
The code can regenerate the calculations without this archive.

`verified_pairs.csv` and `new_mesh_m4.json` are preserved historical results
for the earlier selection and integration test. They are not the current
259-group campaign. No global parameter optimality is claimed.
