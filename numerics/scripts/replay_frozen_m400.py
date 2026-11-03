#!/usr/bin/env python3
"""Re-evaluate selected paper cases using only their frozen inputs and source code.

Extract the reviewer bundle at the repository root first. No historical/ files
are read. Recorded commands are parsed as options for two fixed verifier entry
points; they are never executed as shell text. Each output directory is new.
"""
from __future__ import annotations

import argparse
import csv
import importlib.metadata
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from reproduction_support import now, require, run_sampled_command, sha256

ROOT = Path(__file__).resolve().parents[1]
WORKLIST = ROOT / 'numerical/manifests/m400_reproduction_worklist_20261103_complete.csv'
A_ENTRY = 'code/scripts/certify_region_a.py'
BC_ENTRY = 'code/preserved_bc/05_certify_regions_bc.py'


def read_json(path):
    return json.loads(path.read_text())


def contained(root, relative):
    path = (root / relative).resolve(strict=True)
    require(root.resolve() in path.parents, f'Path leaves case directory: {relative}')
    return path


def stage_command(stage, destination):
    """Relocate known file arguments and reject unrecognized command structure."""
    command = stage['command']
    require(len(command) >= 3 and command[1] == '-u', 'Unexpected verifier command.')
    entry = BC_ENTRY if stage['name'] == 'regions_bc' else A_ENTRY
    require(command[2].endswith('/' + entry), 'Unexpected verifier entry point.')
    old_root = command[2][:-len(entry)]
    result = [sys.executable, '-u', str(destination / entry)]
    options = command[3:]
    require(len(options) % 2 == 0, 'Expected flag/value pairs.')
    seen = set()
    for flag, value in zip(options[::2], options[1::2]):
        require(flag not in seen, f'Duplicate option: {flag}')
        seen.add(flag)
        if flag in {'--config', '--output', '--mesh-dir'}:
            require(value.startswith(old_root), 'Verifier path outside frozen case.')
            rel = Path(value[len(old_root):])
            require(not rel.is_absolute() and '..' not in rel.parts, 'Invalid relative path.')
            value = str(destination / rel)
        elif flag in {'--precision', '--left-segments'}:
            require(value.isdigit() and int(value) > 0, 'Invalid positive integer option.')
            if flag == '--precision':
                require(int(value) == 256, 'Unexpected precision.')
        else:
            raise ValueError(f'Unexpected verifier option: {flag}')
        result.extend([flag, value])
    if entry == A_ENTRY:
        require({'--config', '--output'} <= seen, 'Missing region-(a) paths.')
        if '--precision' not in seen:
            result.extend(['--precision', '256'])
    else:
        require(not options, 'Unexpected regions-(b),(c) options.')
    return result


def inspect_case(row, destination):
    certificate_path = (ROOT / row['fresh_certificate']).resolve(strict=True)
    require(ROOT in certificate_path.parents, 'Certificate outside repository.')
    require(sha256(certificate_path) == row['fresh_certificate_sha256'], 'Certificate hash mismatch.')
    source = certificate_path.parent
    state = read_json(source / 'run_state.json')
    require(state['status'] == 'passed_numerical_regions', 'Source run did not pass.')
    producer_path = source / 'producer_manifest.json'
    # Early pilot states did not pin the producer manifest itself. Their
    # individual input hashes are still checked; the bundle checksum anchors
    # the manifest when reproducing a downloaded archive.
    if 'producer_manifest_sha256' in state:
        require(sha256(producer_path) == state['producer_manifest_sha256'], 'Producer hash mismatch.')
    producer = read_json(producer_path)
    require(bool(producer['inputs']), 'No frozen inputs.')
    for item in producer['inputs']:
        require(sha256(contained(source, item['path'])) == item['sha256'],
                'Frozen input hash mismatch: ' + item['path'])
    cert = read_json(certificate_path)
    for item in cert['components'].values():
        require(sha256(contained(source, item['path'])) == item['sha256'],
                'Component hash mismatch: ' + item['path'])
    require(bool(state['stages']), 'No recorded stages.')
    commands = []
    names = [stage['name'] for stage in state['stages']]
    require(names in (['region_a', 'regions_bc'],
                      ['region_a', 'full_left_edge', 'regions_bc'],
                      ['region_a_parent', 'full_left_edge', 'regions_bc']),
            f'Unexpected stage sequence: {names}')
    for stage in state['stages']:
        require(stage['status'] == 'passed' and stage['returncode'] == 0, 'Failed source stage.')
        commands.append((stage['name'], stage_command(stage, destination)))
    return source, producer, cert, commands


def replay(row, destination):
    source, producer, previous, commands = inspect_case(row, destination)
    destination.mkdir(parents=True, exist_ok=False)
    # Copy inputs only: no old certificates or interval values become outputs.
    for item in producer['inputs']:
        target = destination / item['path']
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(contained(source, item['path']), target)
    manifest = dict(producer)
    manifest.update(kind='fresh_replay_of_frozen_inputs_and_sources', created_at_utc=now(),
                    source_case=str(source.relative_to(ROOT)),
                    source_certificate_sha256=row['fresh_certificate_sha256'],
                    replay_runner_sha256=sha256(Path(__file__)),
                    python=sys.version, python_flint=importlib.metadata.version('python-flint'),
                    numpy=importlib.metadata.version('numpy'))
    manifest_path = destination / 'producer_manifest.json'
    manifest_path.write_text(json.dumps(manifest, indent=2) + '\n')
    state = dict(status='running', case_id=row['case_id'], started_at_utc=now(), stages=[],
                 producer_manifest_sha256=sha256(manifest_path))
    state_path = destination / 'run_state.json'
    def save():
        state_path.write_text(json.dumps(state, indent=2) + '\n')
    save()
    env = {k: v for k, v in os.environ.items() if not k.startswith('POLYMATH_')}
    env.update(POLYMATH_CONFIG=str(destination/'candidate/selected_candidate.json'),
               POLYMATH_OUTPUT=str(destination/'candidate'), PYTHONUNBUFFERED='1',
               OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1',
               VECLIB_MAXIMUM_THREADS='1')
    try:
        for name, command in commands:
            print(f'{row["case_id"]}: {name}', flush=True)
            stage = dict(name=name, command=command, status='running', started_at_utc=now())
            state['stages'].append(stage); save()
            code, seconds, rss, samples = run_sampled_command(
                command, destination, env, destination/(name+'.log'))
            stage.update(returncode=code, elapsed_seconds=seconds, sampled_peak_rss_kib=rss,
                         rss_sample_count=samples, status='passed' if code == 0 else 'failed')
            save()
            require(code == 0, f'{name} failed; inspect {destination}.')
        parent = 'parent' if (destination/'parent/selected_candidate.json').exists() else 'candidate'
        # Use the frozen composition implementation in a separate Python process,
        # so a preceding case cannot leave its modules in sys.modules.
        program = (
            'import sys; from pathlib import Path; from flint import ctx; ctx.prec=256; '
            'sys.path.insert(0, str(Path.cwd()/"code")); '
            'from src.verification.composition import compose; '
            'compose(Path.cwd(), sys.argv[1], "candidate")')
        with (destination/'composition.log').open('x') as log:
            subprocess.run([sys.executable, '-c', program, parent], cwd=destination,
                           env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
        path = destination/'combined_certificate.json'
        result = read_json(path)
        for key in ('m', 'd', 'X', 't0', 'y0', 'q', 'lambda_pair', 'caps', 'finite_M_blocks'):
            require(result[key] == previous[key], f'Replay changed {key}.')
        require(result['region_a_precision_bits'] == result['regions_bc_precision_bits'] == 256,
                'Unexpected effective precision.')
        state.update(status='passed_numerical_regions', certificate=path.name,
                     certificate_sha256=sha256(path),
                     effective_precision_bits={'region_a':256, 'regions_bc':256},
                     finished_at_utc=now())
        print(f'PASS {row["case_id"]}: fresh interval evaluation', flush=True)
    except Exception as error:
        state.update(status='failed', failure=str(error), finished_at_utc=now())
        raise
    finally:
        save()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--case-id', action='append', dest='case_ids')
    p.add_argument('--all', action='store_true', help='Select all 256 groups, sequentially.')
    p.add_argument('--preflight-only', action='store_true')
    p.add_argument('--output', type=Path, help='New directory for fresh results; never overwritten.')
    a = p.parse_args()
    require(bool(a.case_ids) != a.all, 'Choose --case-id (repeatable) or --all.')
    with WORKLIST.open(newline='') as stream:
        rows = list(csv.DictReader(stream))
    if a.case_ids:
        require(len(set(a.case_ids)) == len(a.case_ids), 'Duplicate case id.')
        by_id = {r['case_id']: r for r in rows}
        require(set(a.case_ids) <= by_id.keys(), 'Unknown case id.')
        rows = [by_id[c] for c in a.case_ids]
    require(a.preflight_only or a.output is not None, '--output is required for execution.')
    output = a.output.resolve() if a.output else ROOT/'runs/PREFLIGHT_ONLY'
    require(a.preflight_only or not output.exists(), 'Output directory already exists.')
    for row in rows:
        inspect_case(row, output/row['case_id'])
        print('READY', row['case_id'], flush=True)
    if not a.preflight_only:
        output.mkdir(parents=True, exist_ok=False)
        for row in rows:
            replay(row, output/row['case_id'])


if __name__ == '__main__':
    main()
