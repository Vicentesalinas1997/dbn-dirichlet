# Reviewer bundle for the fresh reevaluation through `m = 400`

This bundle carries the saved outputs for the 256 fresh interval
reevaluations: 242 reference parameter groups with target cap `D=1` and 14
distinct groups with target cap `D=3/4`. It includes each selected case's
certificate components, frozen inputs, frozen source files, and the run
metadata needed by the read-only checkers. Interrupted and superseded attempts
are omitted. The package builder leaves the author's run directories intact.

The archive is intentionally kept outside Git history. The numerical records
are text-heavy and compress to several hundred MiB; adding them as ordinary
repository files would make every clone download a large data bundle. The
author distributes the archive and checksum separately from the GitHub
source. Build it from the author's complete run directories with:

```sh
.venv/bin/python scripts/package_m400_review_bundle.py \
  --output /path/outside/the/repository/m400_reviewer_bundle_20261103.tar.zst
```

The builder checks the 256 worklist rows, every combined-certificate SHA-256,
and the run metadata before packaging. It writes a `.sha256` sidecar. It needs
the `zstd` command-line program. The archive itself is not committed to the
private GitHub repository; the checker, its historical comparison
certificates, and the instructions are tracked there.

## Instructions for a reviewer

1. Clone the private repository and obtain the archive and its `.sha256`
   sidecar from the authors. The archive is about 342 MiB compressed; check
   that the checksum file came from the same source as the archive.
2. Check the download and extract the archive at the repository root:

   ```sh
   shasum -a 256 -c m400_reviewer_bundle_20261103.tar.zst.sha256
   zstd -dc m400_reviewer_bundle_20261103.tar.zst | tar -xf -
   ```

3. Install the small checking environment:

   ```sh
   python3.12 -m venv .venv
   .venv/bin/pip install -r environment/requirements.txt
   ```

4. Run the saved-record checks:

   ```sh
   .venv/bin/python scripts/check_m040_numeric_pilot.py
   .venv/bin/python scripts/check_m400_reproduction.py runs/m400_closure_pilot_20261102_batch_41_100
   .venv/bin/python scripts/check_m400_reproduction.py runs/m400_closure_pilot_20261102_resume_41_100
   .venv/bin/python scripts/check_m400_reproduction.py runs/m400_closure_pilot_20261102_pilot8
   .venv/bin/python scripts/check_m400_reproduction.py runs/m400_closure_pilot_20261102_batch_101_200
   .venv/bin/python scripts/check_m400_reproduction.py runs/m400_closure_pilot_20261102_batch_201_300
   .venv/bin/python scripts/check_m400_reproduction.py runs/m400_closure_pilot_20261103_batch_301_400
   ```

The first checker covers 26 groups with `m <= 40`, checks their frozen inputs
and certificate hashes, and compares 78 saved Arb margins with the earlier
records. It also checks the 18 cap inclusions and eight strip-bound routes.
Its 26 historical comparison certificates are included in the repository.
The six general-run checks cover the remaining 230 groups. The bundle copy of
the initial `41--100` runner metadata selects only its 12 passed groups; the
successful rerun of `m=61` is in the resume run. The interrupted attempt is
not part of the bundle.

These commands check saved records and hashes; they do not rerun Arb. A fresh
interval reevaluation is a separate, substantially longer computation. The
bundle also does not regenerate the historical PARI/GP meshes, repeat the
parameter search, reverify Platt's computation or the paper's analytic
estimates, or prove the global initial-strip hypothesis used for conclusions
with `D=3/4`. These commands are read-only checks of saved records; they do
not constitute a fresh Arb evaluation.
