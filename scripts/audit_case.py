#!/usr/bin/env python3
"""Check case-specific mesh coverage and domain inclusion; do not rerun functions."""
from pathlib import Path
import argparse
import subprocess
import sys

repo = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--m',type=int,required=True)
parser.add_argument('--d',type=int,required=True)
args = parser.parse_args()
programs = {(4,-4):'audit_m4_coverage.py',(7,-7):'audit_m7_coverage.py'}
if (args.m,args.d) not in programs:
    parser.error('No individual coverage auditor is available for this character yet.')
raise SystemExit(subprocess.call([sys.executable,str(repo/'tools'/programs[(args.m,args.d)])],cwd=repo))
