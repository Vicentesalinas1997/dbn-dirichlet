#!/usr/bin/env python3
"""Check all 256 selected saved records, without rerunning or modifying them."""
import argparse
import csv
import json
from collections import defaultdict
from pathlib import Path

from check_m040_numeric_pilot import main as check_small_pilot
from check_m400_reproduction import check_run, require, sha256
from replay_frozen_m400 import inspect_case, WORKLIST, ROOT


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output', type=Path, help='Optional NEW report outside runs/.')
    a = p.parse_args()
    if a.output:
        target = a.output.resolve()
        require(not target.exists(), 'Refusing to overwrite a report.')
        require(ROOT/'runs' not in target.parents, 'Choose an output outside runs/.')
    with WORKLIST.open(newline='') as stream:
        rows = list(csv.DictReader(stream))
    require(len(rows) == len({r['case_id'] for r in rows}) == 256, 'Expected 256 unique groups.')
    require(sum(r['target_cap'] == '1' for r in rows) == 242 and
            sum(r['target_cap'] == '3/4' for r in rows) == 14, 'Unexpected cap counts.')
    grouped = defaultdict(list)
    for row in rows:
        source, _, _, _ = inspect_case(row, ROOT/'runs/PREFLIGHT_ONLY'/row['case_id'])
        if (source.parent/'run_manifest.json').exists():
            grouped[source.parent].append(source.name)
    check_small_pilot()
    reports = [check_run(run, ids) for run, ids in sorted(grouped.items())]
    require(sum(r['passed_groups'] for r in reports) == 230, 'Expected 230 general-run groups.')
    report = dict(status='passed', check_kind='saved_record_validation',
                  recomputed_intervals=False, groups=256, small_pilot_groups=26,
                  general_run_groups=230, worklist_sha256=sha256(WORKLIST),
                  general_runs=reports,
                  limitations=['Checks stored intervals, coverage fields and hashes, not new function evaluations.',
                               'Older pilot producer manifests rely on the distributed archive checksum for their own integrity.',
                               'Not a proof of the analytic estimates, Platt or the initial strip hypothesis.'])
    text = json.dumps(report, indent=2)+'\n'
    if a.output:
        with a.output.open('x') as stream:
            stream.write(text)
    else:
        print(text, end='')
    print('PASS: 256 selected saved records. No interval functions were re-evaluated.')


if __name__ == '__main__':
    main()
