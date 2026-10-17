#!/usr/bin/env python3
"""Reproduce an individually audited case, or retain its completed replay."""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import sys

repo = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--m', type=int, required=True, help='Conductor')
parser.add_argument('--d', type=int, required=True, help='Fundamental discriminant')
parser.add_argument('--prepare-only', action='store_true', help='Freeze inputs without running the numerical stages')
args = parser.parse_args()
plans = {
    (4,-4):('replay_m4.py','m4_audit_20261017'),
    (7,-7):('replay_m7.py','m7_audit_20261017'),
}
if (args.m,args.d) not in plans:
    parser.error('This audited entry point currently supports (m,d)=(4,-4) and (7,-7) only.')
program, directory = plans[(args.m,args.d)]
run = repo / 'runs' / directory
state_file = run / 'replay_state.json'
if state_file.exists() and not args.prepare_only:
    state = json.loads(state_file.read_text())
    if state['status'] == 'passed_saved_code_replay':
        manifest = json.loads((run / 'producer_manifest.json').read_text())
        for item in manifest['inputs']:
            if hashlib.sha256((run/item['path']).read_bytes()).hexdigest() != item['sha256']:
                raise SystemExit('Changed frozen input: '+item['path'])
        if hashlib.sha256((run/state['certificate']).read_bytes()).hexdigest() != state['certificate_sha256']:
            raise SystemExit('The completed certificate has changed.')
        certificate = json.loads((run/state['certificate']).read_text())
        for key in ('region_a_parent','candidate_left_edge','regions_bc'):
            if key in certificate:
                item = certificate[key]
                if hashlib.sha256((run/item['path']).read_bytes()).hexdigest() != item['sha256']:
                    raise SystemExit('Changed composition dependency: '+item['path'])
        print('A completed replay already exists and its recorded input/certificate hashes match.')
        print('No numerical stages were executed in this invocation.')
        print('Results:',run)
        raise SystemExit(0)
    if state['status'] == 'running':
        raise SystemExit('A replay is marked running. Check its process and logs before restarting it.')
command = [sys.executable,str(repo/'tools'/program)]
if args.prepare_only:
    command.append('--prepare-only')
raise SystemExit(subprocess.call(command,cwd=repo))
