#!/usr/bin/env python3
"""Check the complete local archive hashes and saved table arithmetic."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

repo = Path(__file__).resolve().parents[1]
status = subprocess.call([sys.executable,str(repo/'tools/verify_inventory.py')],cwd=repo)
if status:
    raise SystemExit(status)
count = 0
for manifest in sorted((repo/'manifests').glob('*_replay_files.json')):
    for record in json.loads(manifest.read_text()):
        path = repo/record['repository_path']
        if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != record['sha256']:
            raise SystemExit('Changed or missing supplementary file: '+record['repository_path'])
        count += 1
print('Supplementary replay files checked:',count)
