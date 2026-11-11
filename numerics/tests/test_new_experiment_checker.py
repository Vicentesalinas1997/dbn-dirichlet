"""Reject inconsistent saved certificates without changing original calculations."""
import contextlib
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts'))
from check_experiment import check_run


def digest(path): return hashlib.sha256(path.read_bytes()).hexdigest()


class NewExperimentCheckerTest(unittest.TestCase):
    def setUp(self):
        source=Path(os.environ.get('POLYMATH_TEST_RUN',ROOT/'runs/new_mesh_m400/D1_m4_d-4'))
        if not (source/'combined_certificate.json').is_file():
            self.skipTest('Extract the new-mesh archive, or set POLYMATH_TEST_RUN to one full experiment.')
        self.tmp=tempfile.TemporaryDirectory();self.addCleanup(self.tmp.cleanup)
        self.run=Path(self.tmp.name)/'experiment';shutil.copytree(source,self.run)

    def rebind(self, component=None):
        certpath=self.run/'combined_certificate.json';cert=json.loads(certpath.read_text())
        if component:
            cert['components'][component]['sha256']=digest(self.run/cert['components'][component]['path'])
        certpath.write_text(json.dumps(cert))
        statepath=self.run/'run_state.json';state=json.loads(statepath.read_text())
        state['certificate_sha256']=digest(certpath);statepath.write_text(json.dumps(state))

    def test_pass_is_read_only(self):
        before={p.relative_to(self.run):digest(p) for p in self.run.rglob('*') if p.is_file()}
        report=check_run(self.run)
        after={p.relative_to(self.run):digest(p) for p in self.run.rglob('*') if p.is_file()}
        self.assertEqual(before,after);self.assertFalse(report['recomputed_intervals'])
        self.assertTrue(report['composition_rechecked'])

    def test_finite_block_gap_is_rejected(self):
        block=next(self.run.glob('candidate/arb_certification_*/region_b_blocks_arb_*.csv'))
        lines=block.read_text().splitlines();self.assertGreater(len(lines),3)
        block.write_text('\n'.join(lines[:2]+lines[3:])+'\n')
        with self.assertRaisesRegex(ArithmeticError,'block count|Gap'):check_run(self.run)

    def test_left_edge_domain_is_rejected_even_with_updated_hashes(self):
        cert=json.loads((self.run/'combined_certificate.json').read_text())
        path=self.run/cert['components']['full_left_edge']['path']
        record=json.loads(path.read_text());record['left_edge']['full_height_certified']=False
        path.write_text(json.dumps(record));self.rebind('full_left_edge')
        with self.assertRaisesRegex(ArithmeticError,'full left edge'):check_run(self.run)

    def test_extra_claimed_cap_is_rejected(self):
        path=self.run/'combined_certificate.json';cert=json.loads(path.read_text())
        cert['caps'].append('1/2');path.write_text(json.dumps(cert));self.rebind()
        with self.assertRaisesRegex(ValueError,'composition'):check_run(self.run)

    def test_missing_stage_is_rejected(self):
        path=self.run/'run_state.json';state=json.loads(path.read_text());state['stages'].pop()
        path.write_text(json.dumps(state))
        with self.assertRaisesRegex(ValueError,'stage sequence'):check_run(self.run)

    def test_input_change_is_rejected(self):
        path=self.run/'input_parameters.json';cfg=json.loads(path.read_text());cfg['y0']='1/10'
        path.write_text(json.dumps(cfg))
        with self.assertRaisesRegex(ValueError,'hash mismatch'):check_run(self.run)


if __name__=='__main__':unittest.main()
