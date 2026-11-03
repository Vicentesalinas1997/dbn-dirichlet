# Numerical reproduction

Read Appendix B of [the supplement](../../supplements/main.pdf). The source
files are mapped in [CODE_MAP.md](CODE_MAP.md). The final worklist contains
242 reference choices and 14 distinct variants, with exact parameters,
selected certificate paths and SHA-256 hashes.

1. Obtain `m400_reviewer_bundle_20261103.tar.zst` and its `.sha256` sidecar
   from the authors. It is approximately 342 MiB. Verify and extract it inside the `numerics/` directory:

   ```sh
   shasum -a 256 -c m400_reviewer_bundle_20261103.tar.zst.sha256
   zstd -dc m400_reviewer_bundle_20261103.tar.zst | tar -xf -
   ```

2. Prepare the pinned environment:

   ```sh
   python3.12 -m venv .venv
   .venv/bin/pip install -r environment/requirements.txt
   ```

3. Check all selected saved records:

   ```sh
   .venv/bin/python scripts/check_paper_numerics.py
   ```

That command does not re-evaluate L-functions and does not change the saved
runs. `reference-comparisons/` contains only comparison summaries extracted from successful reference
records for the 26 small-pilot comparisons, with original-record hashes. The numerical values are retained; old filesystem paths are omitted.

For a fresh evaluation from the frozen sources and subdivisions:

```sh
.venv/bin/python scripts/replay_frozen_m400.py --case-id D1_m4_d-4 --output runs/reviewer_m4_01
```

The output directory must be new. Select `D1_m7_d-7` for parent composition,
or `D34_m111_d-111` for cap restriction. Replace the case selection with
`--all` for a sequential evaluation of all 256 groups. A preflight check is
optional: `--all --preflight-only` checks available inputs without executing
verifiers. No historical working directory or new PARI/GP mesh search is needed.
The archive preserves each successful computation's frozen sources and inputs;
those snapshots are evidence of the original computations, not alternative
entry points that the reader needs to choose between.

The original campaign covered all 256 groups at 256-bit Arb precision.
Subsequent saved-record checks cover all 256; three selected fresh portability
runs (m4, m7 and the d=-111 variant) also passed on the author's machine.
The latter are not independent-machine replication of the whole campaign.
