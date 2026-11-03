#!/usr/bin/env python3
"""Recompute a GP time mesh and/or a full left edge with maintained Arb kernels."""
from pathlib import Path
import argparse
import json
import sys
from flint import ctx

repo = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(repo))
from src.verification.region_a import RegionAVerifier

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--config',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--mesh-dir',type=Path)
    parser.add_argument('--left-segments',type=int)
    parser.add_argument('--precision',type=int,default=256)
    args = parser.parse_args()
    if not args.mesh_dir and not args.left_segments:
        parser.error('Provide --mesh-dir, --left-segments, or both.')
    if args.precision<128 or (args.left_segments is not None and args.left_segments<1):
        parser.error('Require precision>=128 and left-segments>=1.')
    ctx.prec = args.precision
    verifier = RegionAVerifier(json.loads(args.config.read_text()),args.output.resolve())
    print('Actual Arb precision:',ctx.prec,flush=True)
    print('Certificate:',verifier.report(args.mesh_dir,args.left_segments),flush=True)

if __name__=='__main__': main()
