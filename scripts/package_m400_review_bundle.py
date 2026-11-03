#!/usr/bin/env python3
"""Build a clean-review archive from the 256 passed m <= 400 records.

The archive contains selected successful run directories, frozen inputs and
source snapshots, plus the metadata needed by the read-only checkers. The
source run directories are never modified. The output must be outside the
repository so the large binary does not enter Git history.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
WORKLIST = ROOT / "numerical/manifests/m400_reproduction_worklist_20261103_complete.csv"
PACKAGE_REL = Path("numerical/reviewer_bundle_20261103")


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def link_or_copy(source: Path, destination: Path) -> None:
    destination.parent.mkdir(parents=True, exist_ok=True)
    try:
        os.link(source, destination)
    except OSError:
        shutil.copy2(source, destination)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path,
                        help="Output .tar.zst path outside this repository.")
    parser.add_argument("--zstd", default="zstd", help="zstd executable name or path.")
    parser.add_argument("--overwrite", action="store_true")
    args = parser.parse_args()

    output = args.output.expanduser().resolve()
    try:
        output.relative_to(ROOT)
    except ValueError:
        pass
    else:
        raise SystemExit("Refusing to put the large archive inside the Git repository.")
    if not output.name.endswith(".tar.zst"):
        raise SystemExit("Output name must end in .tar.zst.")
    sidecar = output.with_name(output.name + ".sha256")
    if (output.exists() or sidecar.exists()) and not args.overwrite:
        raise SystemExit("Output already exists; pass --overwrite to replace it.")
    zstd = shutil.which(args.zstd)
    if zstd is None:
        raise SystemExit(f"Cannot find zstd executable: {args.zstd}")

    with WORKLIST.open(newline="", encoding="utf-8") as stream:
        rows = list(csv.DictReader(stream))
    if (len(rows) != 256 or len({r["case_id"] for r in rows}) != 256
            or sum(r["target_cap"] == "1" for r in rows) != 242
            or sum(r["target_cap"] == "3/4" for r in rows) != 14):
        raise SystemExit("Worklist must contain 242 D=1 groups and 14 D=3/4 variants.")
    if any(r["reproduction_status"] == "pending" or not r["fresh_certificate_sha256"]
           for r in rows):
        raise SystemExit("Worklist has pending groups or missing certificate hashes.")

    case_dirs: set[Path] = set()
    grouped_runs: dict[Path, set[str]] = {}
    for row in rows:
        certificate = ROOT / row["fresh_certificate"]
        if not certificate.is_file() or sha256(certificate) != row["fresh_certificate_sha256"]:
            raise SystemExit(f"Missing certificate or hash mismatch: {row['case_id']}")
        case_dir = certificate.parent
        relative = case_dir.relative_to(ROOT)
        case_dirs.add(relative)
        # Runner case directories need not use the name in the global worklist
        # (the eight-group pilot used names such as ``ref_d60``). Find the
        # nearest ancestor carrying the runner's manifest and worklist.
        for ancestor in case_dir.parents:
            if ancestor == ROOT / "runs":
                break
            if (ancestor / "run_manifest.json").is_file() and (ancestor / "worklist.csv").is_file():
                grouped_runs.setdefault(ancestor, set()).add(case_dir.name)
                break
    if len(case_dirs) != 256 or sum(map(len, grouped_runs.values())) != 230:
        raise SystemExit("Unexpected layout: expected 256 cases and 230 runner-managed groups.")

    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="m400-review-bundle-") as temp:
        stage = Path(temp)
        file_count = 0
        data_bytes = 0
        for relative in sorted(case_dirs):
            source_dir = ROOT / relative
            for source in sorted(source_dir.rglob("*")):
                if source.is_symlink():
                    raise SystemExit(f"Unexpected symlink in case data: {source}")
                if source.is_file():
                    link_or_copy(source, stage / source.relative_to(ROOT))
                    file_count += 1
                    data_bytes += source.stat().st_size

        # Include a run worklist and manifest for each general-run root.
        # The original 41--100 attempt contains one interrupted case. Its
        # bundle copy keeps only the 12 passing cases; the successful m=61
        # rerun is included under the separate resume root.
        for run_root, selected in grouped_runs.items():
            work_path = run_root / "worklist.csv"
            manifest_path = run_root / "run_manifest.json"
            if not work_path.is_file() or not manifest_path.is_file():
                raise SystemExit(f"Missing run metadata in {run_root}")
            with work_path.open(newline="", encoding="utf-8") as stream:
                work_rows = list(csv.DictReader(stream))
                fields = list(work_rows[0]) if work_rows else []
            filtered = [r for r in work_rows if r["case_id"] in selected]
            if {r["case_id"] for r in filtered} != selected:
                raise SystemExit(f"Worklist does not cover selected cases in {run_root}")
            relative_root = run_root.relative_to(ROOT)
            staged_work = stage / relative_root / "worklist.csv"
            staged_work.parent.mkdir(parents=True, exist_ok=True)
            with staged_work.open("w", newline="", encoding="utf-8") as stream:
                writer = csv.DictWriter(stream, fieldnames=fields, lineterminator="\r\n")
                writer.writeheader()
                writer.writerows(filtered)
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            manifest["selected_case_ids"] = [
                case_id for case_id in manifest["selected_case_ids"] if case_id in selected
            ]
            manifest["worklist_sha256"] = sha256(staged_work)
            manifest["bundle_note"] = "Curated copy with selected passed cases only; source run unchanged."
            (stage / relative_root / "run_manifest.json").write_text(
                json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

        package_dir = stage / PACKAGE_REL
        package_dir.mkdir(parents=True, exist_ok=True)
        shutil.copy2(WORKLIST, package_dir / "m400_reproduction_worklist_20261103_complete.csv")
        readme_source = ROOT / "numerical/guide/reviewer-bundle-m400.md"
        if not readme_source.is_file():
            raise SystemExit(f"Missing bundle instructions: {readme_source}")
        shutil.copy2(readme_source, package_dir / "README.md")

        contents = []
        for path in sorted(p for p in stage.rglob("*") if p.is_file()):
            contents.append({"path": path.relative_to(stage).as_posix(),
                             "bytes": path.stat().st_size, "sha256": sha256(path)})
        bundle_manifest = {
            "status": "passed_records_packaged",
            "scope": "fresh interval reevaluation records for 3 <= m <= 400",
            "groups": {"D1_reference": 242, "D34_parameter_variants": 14, "total": 256},
            "case_directories": len(case_dirs),
            "general_runner_groups": sum(map(len, grouped_runs.values())),
            "case_files": file_count,
            "case_bytes": data_bytes,
            "read_only_checks": [
                "scripts/check_m040_numeric_pilot.py",
                "scripts/check_m400_reproduction.py on the six roots listed in README.md",
            ],
            "these_checks_rerun_Arb": False,
            "files": contents,
        }
        (package_dir / "bundle_manifest.json").write_text(
            json.dumps(bundle_manifest, indent=2) + "\n", encoding="utf-8")

        temporary_output = output.with_name(output.name + ".tmp")
        temporary_output.unlink(missing_ok=True)
        tar = subprocess.Popen(["tar", "-cf", "-", "-C", str(stage), "."],
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        assert tar.stdout is not None
        compressor = subprocess.Popen([zstd, "-3", "-T2", "-o", str(temporary_output)],
                                      stdin=tar.stdout, stdout=subprocess.PIPE,
                                      stderr=subprocess.PIPE)
        tar.stdout.close()
        _, zerr = compressor.communicate()
        terr = tar.stderr.read() if tar.stderr else b""
        tar_code = tar.wait()
        if compressor.returncode or tar_code:
            temporary_output.unlink(missing_ok=True)
            raise SystemExit("Archive creation failed:\n" + zerr.decode(errors="replace")
                             + terr.decode(errors="replace"))
        temporary_output.replace(output)
        sidecar.write_text(f"{sha256(output)}  {output.name}\n", encoding="utf-8")
        print(f"PASS: {len(rows)} groups; {file_count} case files; "
              f"{data_bytes / 2**20:.2f} MiB uncompressed.")
        print(f"Archive: {output} ({output.stat().st_size / 2**20:.2f} MiB)")
        print(f"SHA-256: {sha256(output)}")


if __name__ == "__main__":
    main()
