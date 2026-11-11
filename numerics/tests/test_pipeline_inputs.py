"""Input/portability regressions for parameter discovery and new-mesh runs."""
import importlib.util
import json
from fractions import Fraction
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'search'))
spec = importlib.util.spec_from_file_location('select_x', ROOT/'search/01_select_all_X.py')
select_x = importlib.util.module_from_spec(spec);spec.loader.exec_module(select_x)


class PipelineInputTests(unittest.TestCase):
    def test_platt_coefficient_uses_conductor_parity(self):
        self.assertEqual(select_x.platt_window(400000, -400000)[0], 387.5)
        self.assertEqual(select_x.platt_window(400000, 400000)[0], 387.5)

    def test_robust_refinement_does_not_exceed_height(self):
        spec = importlib.util.spec_from_file_location('robust_x', ROOT/'search/17_select_robust_X.py')
        module = importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
        candidates = module.refinement_centers(50000000.5, 49999998.0, 50000000.0)
        self.assertGreater(len(candidates), 0)
        self.assertTrue(all(49999998.0 <= x-0.5 <= 50000000.0 for x in candidates))

    def test_retained_configurations_have_exact_inputs(self):
        cases = json.loads((ROOT/'inputs/paper_parameters.json').read_text())['cases']
        self.assertEqual(len(cases), 259)
        for key, cfg in cases.items():
            m, d = int(cfg['m']), int(cfg['d'])
            self.assertEqual(m, abs(d), key)
            q = Fraction(cfg['y0'])**2 + 2*Fraction(cfg['t0'])
            cap = Fraction(str(cfg.get('D_cap', cfg.get('D', 1))))
            self.assertLess(q, cap**2, key)
            self.assertGreaterEqual(Fraction(cfg['X']), 480, key)
            self.assertGreater(int(cfg['M1']), 0, key)
            self.assertTrue(all(m % int(p) for p in cfg['Euler_primes']), key)

    def test_strip_refinement_uses_current_baselines(self):
        sys.path.insert(0, str(ROOT/'scripts'))
        from refine_strip_bounds import targets, bound, STRIP_BOUND
        selected = targets(ROOT)
        self.assertEqual(len(selected), 105)
        self.assertTrue(all(bound(row) >= STRIP_BOUND for row, _ in selected))

    def test_gp_template_has_no_author_path_or_stack_reset(self):
        source = (ROOT/'mesh_generation/region_a.gp').read_text()
        self.assertNotIn('/Users/', source)
        self.assertNotIn('default(parisize,', source)
        self.assertNotIn('default(parisizemax,', source)
        self.assertEqual(source.count('CODE_OUTPUT_ROOT = "";'), 1)

    def test_local_refinement_has_no_auxiliary_dataset_lookup(self):
        source = (ROOT/'search/15_refine_best_pairs_by_D.py').read_text()
        self.assertNotIn('Polymath D criterio', source)
        self.assertNotIn('lambda_candidates_m19860', source)


if __name__ == '__main__':unittest.main()
