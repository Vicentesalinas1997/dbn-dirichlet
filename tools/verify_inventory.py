#!/usr/bin/env python3
"""Verify the archived inventory without the original workspace or dependencies.

This checks file integrity and saved table arithmetic. It does not evaluate
H_t, rerun Arb, establish interval formulas, or independently certify a proof.
"""
from pathlib import Path
from fractions import Fraction as F
import csv,hashlib,json,sys
root=Path(__file__).resolve().parents[1]
manifest=json.loads((root/'manifests/files.json').read_text())
errors=[]
for record in manifest:
 p=root/record['repository_path']
 if not p.is_file():errors.append(['missing',record['repository_path']]);continue
 if p.stat().st_size!=record['bytes']:errors.append(['size',record['repository_path']])
 if hashlib.sha256(p.read_bytes()).hexdigest()!=record['sha256']:errors.append(['sha256',record['repository_path']])
rows=list(csv.DictReader((root/'tables/retained_pairs_D1_D34.csv').open()))
seen=set()
for r in rows:
 key=(int(r['m']),int(r['d']),r['D'])
 if key in seen:errors.append(['duplicate',key])
 seen.add(key)
 if r['passed']=='True':
  t,y=F(r['t0']),F(r['y0']);lam=t+y*y/2;D=F(r['D'])
  if F(r['lambda'])!=lam or F(r['U_D'])!=min(lam,D*D/2):errors.append(['arithmetic',key])
  if not (t>0 and y>0 and y*y+2*t<D*D):errors.append(['admissibility',key])
 else:
  if F(r['U_D'])!=F(r['D'])**2/2:errors.append(['strip_fallback',key])
print(json.dumps({'scope':'integrity and exact saved-table checks only',
 'archived_files_checked':len(manifest),'table_rows_checked':len(rows),
 'errors':errors,'proof_run_replayed':False},indent=2))
sys.exit(1 if errors else 0)
