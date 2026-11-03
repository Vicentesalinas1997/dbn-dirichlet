"""Regression checks using one preserved case, copied to a temporary tree.

Requires the reviewer bundle. Nothing in runs/ is changed.
"""
import contextlib
import csv
import io
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'scripts'))
from check_m400_reproduction import check_run, sha256
from replay_frozen_m400 import stage_command

SOURCE = ROOT/'runs/m400_closure_pilot_20261103_batch_301_400'
CASE = 'D1_m301_d301'


class SavedRecordsTest(unittest.TestCase):
    def setUp(self):
        if not (SOURCE/CASE).is_dir():
            self.skipTest('Extract the reviewer bundle to run the integrity regression tests.')
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.run = Path(self.tmp.name)
        shutil.copytree(SOURCE/CASE, self.run/CASE)
        with (SOURCE/'worklist.csv').open(newline='') as stream:
            rows = list(csv.DictReader(stream))
        with (self.run/'worklist.csv').open('w') as stream:
            writer = csv.DictWriter(stream, fieldnames=rows[0].keys())
            writer.writeheader(); writer.writerows(r for r in rows if r['case_id'] == CASE)
        manifest = json.loads((SOURCE/'run_manifest.json').read_text())
        manifest.update(selected_case_ids=[CASE], worklist_sha256=sha256(self.run/'worklist.csv'))
        (self.run/'run_manifest.json').write_text(json.dumps(manifest))
        self.case = self.run/CASE
        self.state = json.loads((self.case/'run_state.json').read_text())
        self.certificate = self.case/self.state['certificate']

    def check(self):
        with contextlib.redirect_stdout(io.StringIO()):
            return check_run(self.run)

    def test_valid_run_is_read_only(self):
        before = {str(p.relative_to(self.run)): sha256(p) for p in self.run.rglob('*') if p.is_file()}
        result = self.check()
        after = {str(p.relative_to(self.run)): sha256(p) for p in self.run.rglob('*') if p.is_file()}
        self.assertEqual(before, after)
        self.assertEqual(result['check_kind'], 'saved_record_validation')
        self.assertFalse(result['recomputed_intervals'])

    def test_changed_left_bound_is_rejected(self):
        cert = json.loads(self.certificate.read_text())
        path = self.case/cert['components']['full_left_edge']['path']
        data = json.loads(path.read_text()); data['left_edge']['L_a_lower_bound'] = '999'
        path.write_text(json.dumps(data))
        with self.assertRaisesRegex(ValueError, 'component hash mismatch'):
            self.check()

    def test_missing_component_is_rejected(self):
        cert = json.loads(self.certificate.read_text())
        (self.case/cert['components']['region_a']['path']).unlink()
        with self.assertRaisesRegex(ValueError, 'component hash mismatch'):
            self.check()

    def test_changed_frozen_input_is_rejected(self):
        manifest = json.loads((self.case/'producer_manifest.json').read_text())
        path = self.case/manifest['inputs'][0]['path']
        path.write_text(path.read_text()+'\n# changed\n')
        with self.assertRaisesRegex(ValueError, 'input hash mismatch'):
            self.check()

    def test_unknown_selection_is_rejected(self):
        with self.assertRaisesRegex(ValueError, 'not selected'):
            check_run(self.run, ['not_a_case'])

    def test_missing_stages_are_rejected(self):
        self.state['stages'] = []
        (self.case/'run_state.json').write_text(json.dumps(self.state))
        with self.assertRaisesRegex(ValueError, 'subprocess failed'):
            self.check()

    def test_replay_rejects_unknown_option(self):
        stage = dict(name='region_a', command=['python','-u','/old/code/scripts/certify_region_a.py','--unknown','1'])
        with self.assertRaisesRegex(ValueError, 'Unexpected verifier option'):
            stage_command(stage, self.run)

    def test_replay_rejects_path_traversal(self):
        stage = dict(name='region_a', command=['python','-u','/old/code/scripts/certify_region_a.py','--config','/old/../outside.json'])
        with self.assertRaisesRegex(ValueError, 'Invalid relative path'):
            stage_command(stage, self.run)


if __name__ == '__main__':
    unittest.main()
