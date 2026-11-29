import unittest
from continuous_proof_controller import diagnostics, select_run, strict_pass, BRANCH

class ControllerTests(unittest.TestCase):
    def test_diagnostics(self):
        log = "2026-11-28T23:00:00.000Z error: PaperIIClean/CuspBranchClusters.lean:124:68: unexpected token\n"
        self.assertEqual(diagnostics(log)[0]["line"], 124)
        self.assertEqual(diagnostics("error: scripts/not_lean.py:1:2: bad"), [])
    def test_exact_head(self):
        runs = [{"id": 4, "head_sha":"old", "head_branch":BRANCH},
                {"id": 3, "head_sha":"current", "head_branch":BRANCH},
                {"id": 5, "head_sha":"current", "head_branch":"main"}]
        self.assertEqual(select_run(runs, "current")["id"], 3)
        self.assertIsNone(select_run(runs, "missing"))
    def test_audit(self):
        jobs = [{"conclusion":"success", "steps":[{"name":"Run strict axiom audit and regression tests","conclusion":"success"}]}]
        self.assertTrue(strict_pass({"conclusion":"success"},jobs))
        self.assertFalse(strict_pass({"conclusion":"failure"},jobs))
        self.assertFalse(strict_pass({"conclusion":"success"},[]))
if __name__ == "__main__":
    unittest.main()
