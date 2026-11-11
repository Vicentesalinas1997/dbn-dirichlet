#!/usr/bin/env python3
"""Sequential, resumable new-mesh calculations for the retained parameter groups."""
import argparse
import fcntl
import json
from pathlib import Path
import subprocess
import sys
import time

from check_experiment import check_run
from reproduction_support import require, sha256, now

ROOT = Path(__file__).resolve().parents[1]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output', type=Path, required=True, help='New campaign directory, or the same directory to resume')
    p.add_argument('--min-m', type=int, default=3)
    p.add_argument('--max-m', type=int, default=400)
    p.add_argument('--gp', default='gp')
    a = p.parse_args()
    require(3 <= a.min_m <= a.max_m <= 400, 'Choose 3 <= min-m <= max-m <= 400.')
    cases = json.loads((ROOT/'inputs/paper_parameters.json').read_text())['cases']
    cases = {k:v for k,v in cases.items() if a.min_m <= int(v['m']) <= a.max_m}
    require(bool(cases), 'No retained cases selected.')
    out = a.output.resolve(); out.mkdir(parents=True, exist_ok=True)
    plan = dict(case_ids=list(cases), parameters_sha256=sha256(ROOT/'inputs/paper_parameters.json'),
                producer_source_sha256={str(p.relative_to(ROOT)):sha256(p)
                  for folder in ('src','scripts','mesh_generation')
                  for p in sorted((ROOT/folder).rglob('*'))
                  if p.is_file() and p.suffix in ('.py','.gp')})
    manifest = out/'campaign_manifest.json'
    if manifest.exists():
        require(json.loads(manifest.read_text()) == plan, 'Campaign inputs or sources changed; choose a new directory.')
    else:
        require(not any(p.name != '.lock' for p in out.iterdir()), 'Use a new output directory.')
        with manifest.open('x') as f: json.dump(plan,f,indent=2)
    with (out/'.lock').open('a') as lock:
        try: fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError: p.exit(1, 'This campaign is already running.\n')
        state = dict(started_or_resumed_at_utc=now(), status='running', cases={})
        for i,(key,cfg) in enumerate(cases.items(),1):
            if (out/'STOP').exists():
                state['status']='stopped_between_cases'; break
            run=out/key
            if run.exists():
                require(json.loads((run/'input_parameters.json').read_text()) == cfg, 'Resume input mismatch: '+key)
                report=check_run(run)
                print(f'[{i}/{len(cases)}] already checked: {key}',flush=True)
            else:
                cfgpath=out/(key+'.input.json')
                with cfgpath.open('x') as f: json.dump(cfg,f,indent=2)
                print(f'[{i}/{len(cases)}] calculating: {key}',flush=True)
                started=time.monotonic()
                with (out/(key+'.log')).open('x') as log:
                    result=subprocess.run([sys.executable,'-u',str(ROOT/'scripts/run_from_parameters.py'),
                        '--config',str(cfgpath),'--output',str(run),'--gp',a.gp],stdout=log,stderr=subprocess.STDOUT)
                require(result.returncode==0, 'A calculation failed; preserve its directory and inspect '+key+'.log')
                report=check_run(run)
                print(f'{key}: passed ({time.monotonic()-started:.1f} s)',flush=True)
            required_cap='3/4' if key.startswith('D34_') else '1'
            require(required_cap in report['caps'], 'Required cap absent: '+key)
            state['cases'][key]=report
            (out/'campaign_state.json').write_text(json.dumps(state,indent=2)+'\n')
        else: state['status']='passed_numerical_regions'
        state['finished_or_stopped_at_utc']=now()
        (out/'campaign_state.json').write_text(json.dumps(state,indent=2)+'\n')
        print(state['status'],len(state['cases']),'of',len(cases),flush=True)


if __name__ == '__main__': main()
