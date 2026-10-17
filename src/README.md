# Source checkpoint

`reference_snapshot/` preserves the current programs byte for byte. Consult
`../docs/program-map.md` for their separate roles and execution order.
Frozen historical producer copies live under `../historical/workspace/`
with their original batch manifests. Current sources are not claimed to
be the producer of every historical result. A maintained portable interface
will be introduced after provenance and formula audits.
