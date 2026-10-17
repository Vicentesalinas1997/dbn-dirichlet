#!/usr/bin/env python3
"""Collect immutable copies and audit saved data; do not replay a proof run.

The source workspace is read-only. Historical JSON/CSV files are copied byte
for byte, including their old absolute path strings. A separate manifest maps
these to portable repository paths. No numerical verifier is imported.
"""
from __future__ import annotations
import argparse, ast, csv, hashlib, json, re, shutil
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--source-root',required=True,type=Path)
parser.add_argument('--repo-root',type=Path,default=Path(__file__).resolve().parents[1])
args=parser.parse_args()
root=args.source_root.resolve(); repo=args.repo_root.resolve()
assert repo!=root and root.is_dir()
files={};issues=[];warnings=[];queue=[];objects={};configs={};code_inventory=[];source_sets=[]

def issue(kind,**data): issues.append(dict(kind=kind,**data))
def warning(kind,**data): warnings.append(dict(kind=kind,**data))
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def capture(path,kind,destination=None):
 path=Path(path).resolve()
 if not path.is_relative_to(root):
  issue('path_outside_source_workspace',path=str(path));return None
 rel=path.relative_to(root).as_posix()
 if rel in files:return rel
 if not path.is_file():
  issue('missing_file',path=rel,role=kind);return None
 if destination is None:destination=Path('historical/workspace')/rel
 dest=repo/destination;dest.parent.mkdir(parents=True,exist_ok=True)
 h=digest(path)
 if dest.exists() and digest(dest)!=h:
  raise RuntimeError(f'Refusing to overwrite a changed archived copy: {dest}')
 if not dest.exists():shutil.copyfile(path,dest)
 files[rel]={'origin_relative':rel,'repository_path':Path(destination).as_posix(),
             'sha256':h,'bytes':path.stat().st_size,'role':kind}
 assert digest(dest)==h
 return rel

def read_json(path):
 p=Path(path).resolve()
 if p in objects:return objects[p]
 try:j=json.loads(p.read_text())
 except Exception as e:issue('unreadable_json',path=str(p),error=str(e));return None
 objects[p]=j;return j

def bounds(text):
 s=str(text).strip().strip('[]').strip()
 if '+/-' in s:
  a,b=s.split('+/-');c=F(a.strip()) if a.strip() else F(0);r=F(b.strip())
  if r<0:raise ValueError('negative interval radius')
  return c-r,c+r
 return F(s),F(s)
def positive(text,**context):
 try:
  if bounds(text)[0]<=0:issue('saved_interval_not_strictly_positive',value=text,**context)
 except (ValueError,TypeError,ZeroDivisionError) as e:issue('unparsed_saved_interval',value=text,error=str(e),**context)

def rational_equal(actual,expected):
 try:return F(str(actual))==F(str(expected))
 except (ValueError,TypeError,ZeroDivisionError):return False

def squarefree(n):
 n=abs(n);return n>0 and all(n%(p*p) for p in range(2,int(n**.5)+1))
def fundamental(d):
 return d%4==1 and squarefree(d) or d%4==0 and (d//4)%4 in (2,3) and squarefree(d//4)

def check_config(p,report):
 j=read_json(p)
 return isinstance(j,dict) and all(rational_equal(j.get(k),report.get(k)) for k in ('m','d','t0','y0','X'))

csvsource=root/'revision_m400_20261014/certified_pairs_m400.csv'
capture(csvsource,'original_historical_table',Path('tables/certified_pairs_m400_historical.csv'))
rows=[r for r in csv.DictReader(csvsource.open()) if r['D'] in ('1','3/4')]
with (repo/'tables/retained_pairs_D1_D34.csv').open('w',newline='') as f:
 w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
main=root/'revision_paso08b_Platt_publicado/Main_paso08b_Platt_publicado.tex'
capture(main,'current_manuscript',Path('manuscript/Main.tex'))
capture(main.parent/'setup.tex','manuscript_setup',Path('manuscript/setup.tex'))
for p in sorted((main.parent/'img').glob('*')):
 if p.is_file():capture(p,'manuscript_figure',Path('manuscript/img')/p.name)
code=root/'codigosfinales2'
for p in sorted(code.iterdir()):
 if p.is_file() and p.suffix in ('.py','.gp'):
  rel=capture(p,'current_reference_source',Path('src/reference_snapshot')/p.name)
  if p.suffix=='.py':
   try:ast.parse(p.read_text())
   except SyntaxError as e:issue('python_syntax_error',path=rel,error=str(e))
  prefix=p.name.split('_')[0]
  role=('search' if prefix in ('01','02','02b','15','17','31') else
        'gp_mesh' if prefix=='03' else 'interval_verifier' if prefix in ('04','05') and 'certify' in p.name else
        'figure_generator' if 'plot' in p.name or 'figure' in p.name else
        'shared_module' if p.name in ('quadratic_characters.py','screening_core.py') else 'batch_or_reporting')
  code_inventory.append({'filename':p.name,'role':role,'sha256':files[rel]['sha256'],
                         'execution_status':'not replayed; original paths may need relocation'})
# Only known run manifests provide producer provenance; a current file with the
# same name is never silently substituted for a producer source.
for p in sorted((code/'output').glob('*checkpointed/manifest.json')):
 j=read_json(p)
 if not isinstance(j,dict) or 'source_sha256' not in j:continue
 capture(p,'producer_manifest')
 matched=[]
 for name,sha in j['source_sha256'].items():
  fp=p.parent/'code'/name;rel=capture(fp,'frozen_producer_source')
  ok=rel is not None and files[rel]['sha256']==sha
  if not ok:issue('producer_source_hash_mismatch',manifest=str(p.relative_to(root)),filename=name)
  matched.append(ok)
 source_sets.append({'manifest_origin':p.relative_to(root).as_posix(),'conductors':j['conductors'],
                     'all_declared_source_hashes_match':all(matched),
                     'source_count':len(matched),'inference_limit':'hashes confirm saved source copies, not correctness or runtime usage'})

keys={'csv_certificate','block_csv','left_edge_certificate','bottom_edge_certificate_reused',
      'parent_certificate','region_a_parent_certificate','region_b_c_certificate',
      'region_a_csv','left_edge_csv','certificate'}
def links(j):
 if isinstance(j,dict):
  for k,v in j.items():
   if k in keys and isinstance(v,str) and v.startswith(str(root)):
    queue.append((Path(v),'linked_evidence'))
   if isinstance(v,(dict,list)):links(v)
 elif isinstance(j,list):
  for v in j:links(v)

cases=[];seenkeys=set();source_paths=set()
for r in rows:
 key=(int(r['m']),int(r['d']),r['D']);label=f'm{key[0]}_d{key[1]}_D{key[2]}'
 if key in seenkeys:issue('duplicate_table_row',case=label)
 seenkeys.add(key)
 m,d,D=key
 if m!=abs(d) or not fundamental(d):issue('invalid_character_identifier',case=label)
 passed=r['passed']=='True'
 c={'case':label,'m':m,'d':d,'D':D,'reported_passed':passed,'status':r['status'],
    'certificate_origin':None,'config_origin':None,'producer_manifest_origin':None,
    'configuration_status':'not applicable','producer_provenance':'not yet established'}
 if not passed:
  if F(r['U_D'])!=F(D)**2/2:issue('incorrect_strip_fallback',case=label)
  c['check_scope']='no retained candidate; no impossibility assertion';cases.append(c);continue
 t,y=F(r['t0']),F(r['y0']);lam=t+y*y/2
 if F(r['lambda'])!=lam or F(r['U_D'])!=min(lam,F(D)**2/2):issue('incorrect_exact_pair_arithmetic',case=label)
 if not (t>0 and y>0 and y*y+2*t<F(D)**2):issue('inadmissible_retained_pair',case=label)
 X=F(r['X']);A=F(15,2) if m%2==0 else F(15,4)
 h=max(F(10**8,m),200+A*F(10**7,m));width=100+F(4500,m)
 if not 2*h-width<=X<=2*h:issue('X_outside_Platt_window',case=label)
 for k in ('region_a_margin','bottom_clearance','tail_clearance'):positive(r[k],case=label,field=k)
 p=Path(r['certificate']).resolve();source_paths.add(p);queue.append((p,'retained_certificate'))
 c['certificate_origin']=p.relative_to(root).as_posix()
 if r['audit']:queue.append((Path(r['audit']),'reuse_or_batch_audit'))
 j=read_json(p)
 if isinstance(j,dict):
  for k in ('m','d','t0','y0'):
   if not rational_equal(j.get(k),r[k]):issue('certificate_parameter_mismatch',case=label,field=k)
  if j.get('status')=='passed':
   if not rational_equal(j.get('X'),r['X']):issue('certificate_X_mismatch',case=label)
   a=j.get('region_a',{});bc=j.get('region_b_c',{});b=bc.get('region_b',{});tail=bc.get('region_c',{})
   flags={'E50_remainder_below_eta_num':j.get('E50_remainder_below_eta_num'),
          'all_polygon_windings_isolate_zero':a.get('all_polygon_windings_isolate_zero'),
          'all_time_margins_positive':a.get('all_endpoint_and_moving_time_margins_positive'),
          'all_four_edges_certified':b.get('all_four_edges_certified'),
          'tail_monotonicity_1':tail.get('monotonicity_condition_1'),
          'tail_monotonicity_2':tail.get('monotonicity_condition_2')}
   for k,v in flags.items():
    if v is not True:issue('certificate_flag_not_true',case=label,field=k,value=v)
   for k,v in [('a',a.get('minimum_moving_time_interval_margin_lower')),
               ('b',b.get('minimum_bottom_edge_clearance_lower')),('c',tail.get('claim_c_clearance_lower'))]:
    positive(v,case=label,field=k)
   # Do not use the shared output/selected_candidate.json: it is mutable and
   # can describe a different run. Find an exact local tuple match instead.
   for ancestor in p.parents:
    if ancestor==code/'output':break
    cp=ancestor/'selected_candidate.json'
    if cp.is_file() and check_config(cp,j):
     capture(cp,'exact_matching_configuration');configs[p]=cp
     c['config_origin']=cp.relative_to(root).as_posix();c['configuration_status']='exact tuple match'
     for n in ('selected_candidate.gp','gp_config.gp'):
      if (ancestor/n).is_file():capture(ancestor/n,'generated_gp_configuration')
     for sub in ('gp_region_a_full_boundary_time','gp_region_a_left_edge'):
      for fp in sorted((ancestor/sub).glob('*.csv')):capture(fp,'GP_mesh_or_diagnostic')
     break
   if p not in configs:warning('exact_local_configuration_not_found',case=label,certificate=c['certificate_origin'])
  elif j.get('status')=='passed_by_composition':
   c['configuration_status']='composed; parent and b/c parameters require separate checks'
   c['check_scope']='composition identified; full inclusion audit deferred to step 2'
  else:issue('unexpected_certificate_status',case=label,status=j.get('status'))
  for ancestor in p.parents:
   mp=ancestor/'manifest.json'
   if mp.is_file() and any(s['manifest_origin']==mp.relative_to(root).as_posix() for s in source_sets):
    c['producer_manifest_origin']=mp.relative_to(root).as_posix()
    c['producer_provenance']='saved producer sources match manifest; runtime linkage still pending'
    break
  if not c['producer_manifest_origin']:
   warning('producer_manifest_not_linked',case=label,certificate=c['certificate_origin'])
 cases.append(c)
expected={(abs(d),d,D) for d in range(-400,401) if 3<=abs(d)<=400 and fundamental(d) for D in ('1','3/4')}
if seenkeys!=expected:issue('character_cap_coverage_mismatch',missing=sorted(expected-seenkeys),extra=sorted(seenkeys-expected))
# Follow only explicit evidence links. Broad summaries are not recursively
# imported, to avoid silently turning this inventory into an unrelated audit.
visited=set();detail_rows=0;detail_csv_count=0
while queue:
 p,role=queue.pop();p=p.resolve()
 if p in visited:continue
 visited.add(p);rel=capture(p,role)
 if rel is None:continue
 if p.suffix=='.json':
  j=read_json(p)
  if j is not None:links(j)
 elif p.suffix=='.csv':
  if 'gp_' in p.as_posix():continue
  detail_csv_count+=1
  with p.open(newline='') as f:
   previous_hi=None
   for n,row in enumerate(csv.DictReader(f),2):
    detail_rows+=1
    for k in ('endpoint_margin_lower','interval_margin_lower','top_clearance_lower','bottom_clearance_lower'):
     value=row.get(k)
     if value and value not in ('inherited','not applicable'):positive(value,path=rel,line=n,field=k)
    if row.get('winding_interval'):
     try:
      lo,hi=bounds(row['winding_interval'])
      if not (-F(1,2)<lo and hi<F(1,2)):issue('winding_does_not_isolate_zero',path=rel,line=n)
     except ValueError:issue('unparsed_winding_interval',path=rel,line=n)
    if row.get('Mlo') and row.get('Mhi'):
     lo,hi=int(row['Mlo']),int(row['Mhi'])
     if hi<lo or previous_hi is not None and lo!=previous_hi+1:issue('saved_M_block_gap',path=rel,line=n)
     previous_hi=hi

# Record the current dependency versions separately; these are not evidence
# about the environment of older runs.
for mp in sorted((root/'revision_riemann_siegel/verification_dependencies').glob('*.dist-info/METADATA')):
 lines=mp.read_text().splitlines()
 versions=[x for x in lines if x.startswith(('Name:','Version:'))]
 (repo/'environment/available_vendor_metadata.txt').write_text('Observed local metadata, not a reconstructed historical environment.\n'+'\n'.join(versions)+'\n')
summary={'scope':'Saved-data inventory and exact readback; no proof-run replay or complete verifier audit',
 'manuscript_sha256':digest(main),'caps':['1','3/4'],'table_rows':len(rows),
 'characters':len({(r['m'],r['d']) for r in rows}),'conductors':len({r['m'] for r in rows}),
 'reported_passed_rows':sum(c['reported_passed'] for c in cases),
 'distinct_retained_certificate_files':len(source_paths),
 'unique_matching_configuration_files':len(set(configs.values())),
 'producer_source_sets':len(source_sets),'archived_files':len(files),
 'archived_bytes':sum(x['bytes'] for x in files.values()),'saved_detail_csv_files_read':detail_csv_count,
 'saved_detail_rows_read':detail_rows,'issue_count':len(issues),'warning_count':len(warnings),
 'warning_counts':dict(Counter(w['kind'] for w in warnings)),
 'remote_created':False,'remote_visibility_verified':False,'proof_certification_completed':False}
for name,value in [('files',list(files.values()))]:
 (repo/f'manifests/{name}.json').write_text(json.dumps(value,indent=2)+'\n')
for name,value in [('step01_summary',summary),('step01_issues',issues),('step01_warnings',warnings),
                   ('source_sets',source_sets),('code_inventory',code_inventory),('cases',cases)]:
 (repo/f'audit/{name}.json').write_text(json.dumps(value,indent=2)+'\n')
with (repo/'audit/cases.csv').open('w',newline='') as f:
 cols=sorted({k for c in cases for k in c});w=csv.DictWriter(f,fieldnames=cols);w.writeheader();w.writerows(cases)
print(json.dumps(summary,indent=2));print('FIRST ISSUES',json.dumps(issues[:12],indent=2))
raise SystemExit(1 if issues else 0)
