# Verification of the current selection

The 11 November 2026 post-run review passed all 259 current groups and
all 242 appendix rows. The latter were compared using exact fractions,
including both signed difference columns and their rounding directions.
The record review checked all 15,390 finite blocks, the full left edge,
all component hashes, tail conditions and domain composition. It used
saved interval enclosures and did not repeat function evaluations.

The selected successful computations themselves used new PARI/GP meshes
and Arb at 256 bits. Their inputs, margins, times and certificate hashes
are in `new_mesh_m400.csv`. The extracted archive passed the same checks
for all 259 groups; its 10,101 file hashes also matched.

20 regression tests passed, including rejection of missing stages, altered
caps, inconsistent left edges and gaps in finite blocks. The new campaign
resume path was checked on a passed m4 run. Numerical verification kernels
were preserved; the composition routine only gained an optional read-only
return mode used by the strengthened checker. Lean proofs were unchanged.

The computational closure concerns the current table through m=400. The
analytic estimates, Platt's result and the D=3/4 initial global strip remain
mathematical inputs. Parameter searches are heuristic. The large archive
is supplied separately by the authors; see `new_mesh_m400_archive.json`.
