#!/usr/bin/env python3
"""Prepare an isolated GP run from an exact JSON case configuration.

Numerical functions are copied unchanged. Only the output root and execution
switches are substituted in the working copy. Historical sources are retained.
"""
from pathlib import Path
from fractions import Fraction
from datetime import datetime, timezone
import argparse
import hashlib
import json
import math
import re
import shutil

repo = Path(__file__).resolve().parents[1]

def squarefree(n):
    return n > 0 and all(n % (p*p) for p in range(2, math.isqrt(n)+1))

def fundamental(d):
    return ((d % 4 == 1 and squarefree(abs(d))) or
            (d % 4 == 0 and (d//4) % 4 in (2,3) and squarefree(abs(d//4))))

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--config',type=Path,required=True,help='Exact JSON case configuration')
    parser.add_argument('--output',type=Path,required=True,help='NEW output directory; existing folders are rejected')
    parser.add_argument('--check-only',action='store_true',help='Prepare a short GP load/configuration check, without meshes')
    parser.add_argument('--error-scan',action='store_true',help='Enable the optional floating-point heat-integral residual scan')
    parser.add_argument('--comparison-data',action='store_true',help='Enable the optional finite-x comparison data export')
    args = parser.parse_args()
    config_path = args.config.resolve()
    config = json.loads(config_path.read_text())
    # Parse all numeric input before generating any GP code.
    values = {key:Fraction(str(config[key])) for key in ('m','d','X','t0','y0')}
    if any(values[key].denominator != 1 for key in ('m','d')):
        parser.error('m and d must be integers.')
    m,d = int(values['m']),int(values['d'])
    if not (3<=m<=400000 and abs(d)==m and fundamental(d)):
        parser.error('Require a real primitive character indexed by a fundamental discriminant d, with m=|d| in [3,400000].')
    cap = Fraction(str(config.get('D_cap',config.get('D','1'))))
    if cap not in (Fraction(1),Fraction(3,4)):
        parser.error('New preparations retain D=1 and D=3/4 only.')
    if 'D' in config and Fraction(str(config['D'])) != cap:
        parser.error('D and D_cap disagree.')
    if not (values['X']>=480 and values['t0']>0 and values['y0']>0 and values['y0']**2+2*values['t0']<cap**2):
        parser.error('Require X>=480, t0>0, y0>0 and y0^2+2t0<D_cap^2.')
    A = Fraction(15,2) if m % 2 == 0 else Fraction(15,4)
    height = max(Fraction(10**8,m), 200 + A*Fraction(10**7,m))
    if values['X'] > 2*height:
        parser.error('X exceeds twice the finite GRH verification height used in the paper.')
    geometry = config.get('geometry_mode','moving_strip')
    if geometry not in ('moving_strip','fixed_box'):
        parser.error('Unsupported geometry_mode.')
    if args.check_only and (args.error_scan or args.comparison_data):
        parser.error('A load check cannot also request numerical scans.')
    run = args.output.resolve()
    # The preserved GP utilities quote shell paths with single quotes.
    if any(ch in str(run) for ch in ("'",'"','\\','\n','\r')):
        parser.error('This GP working directory cannot contain quotes, backslashes or line breaks.')
    source = repo/'mesh_generation/region_a.gp'
    original = source.read_bytes().decode('utf-8')
    working,n = re.subn(r'^CODE_OUTPUT_ROOT = .*?;$','CODE_OUTPUT_ROOT = '+json.dumps(str(run),ensure_ascii=False)+';',original,flags=re.M)
    if n != 1:
        raise RuntimeError('Expected exactly one output-root assignment in the frozen GP source.')
    switches = {'RUN_LEFT_EDGE_CHECK':not args.check_only,
                'RUN_FULL_BOUNDARY_TIME_CHECK':not args.check_only,
                'RUN_ERROR_SCAN':args.error_scan,
                'RUN_RIEMANN_SIEGEL_COMPARISONS':args.comparison_data}
    for key,value in switches.items():
        working,n = re.subn(r'^'+key+r' = [01];$',key+' = '+str(int(value))+';',working,flags=re.M)
        if n != 1:
            raise RuntimeError('Expected exactly one run switch: '+key)
    if args.check_only:
        working += '\n/* Load/configuration check only: no proof or mesh is produced. */\n'
        working += 'if(m!=abs(d),error("Conductor mismatch"));\n'
        working += 'if(y0^2+2*t0>=D_CAP^2,error("Inadmissible strip parameters"));\n'
        working += 'if(char_parity!=if(d<0,1,0),error("Parity mismatch"));\n'
        working += 'print("GP_LOAD_CHECK_PASS m=",m,"; d=",d,"; M=",ML(X,t0,m));\n'
    # No partially prepared or previous run is overwritten.
    try:
        run.mkdir(parents=True,exist_ok=False)
    except FileExistsError:
        parser.error('The run folder already exists; choose a new output directory. Existing results are never overwritten.')
    (run/'source').mkdir()
    shutil.copyfile(source,run/'source/region_a_reference.gp')
    shutil.copyfile(config_path,run/'selected_candidate.json')
    lines=['/* Exact input; numerical search and GP samples are not certificates. */']
    lines += [f'{key} = {values[key]};' for key in ('m','d','X','y0','t0')]
    lines += [f'D_CAP = {cap};',f'REGION_A_MOVING = {int(geometry=="moving_strip")};']
    (run/'selected_candidate.gp').write_text('\n'.join(lines)+'\n')
    (run/'region_a.gp').write_text(working)
    files = ('source/region_a_reference.gp','selected_candidate.json','selected_candidate.gp','region_a.gp')
    manifest = {'prepared_at_utc':datetime.now(timezone.utc).isoformat(),'m':m,'d':d,'D':str(cap),
                'mode':'load_check_only' if args.check_only else 'GP_mesh_and_optional_diagnostics',
                'run_switches':switches,'reference_source_sha256':digest(source),
                'changes_to_working_copy':['output-root assignment','four execution switches'] + (['appended load checks'] if args.check_only else []),
                'numerical_functions_modified':False,'GP_execution_performed_by_preparer':False,
                'scope':'Input preparation only; GP samples do not replace interval verification.',
                'files':[{'path':name,'sha256':digest(run/name)} for name in files]}
    (run/'preparation_manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print('Prepared:',run)
    print('In PARI/GP, execute:')
    print('\\r "'+str(run/'region_a.gp')+'"')
    print('This prepares a load check only.' if args.check_only else 'GP builds meshes and diagnostics; interval verification remains a separate stage.')

if __name__=='__main__':
    main()
