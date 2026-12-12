"""Regression checks on the independent public-fixture oracle and audit parser."""
import contextlib
import io
import tempfile
import unittest
from pathlib import Path

from audit import audit, oracle


class AuditTests(unittest.TestCase):
    def test_equal_cost_different_verdict(self):
        results = oracle(2)
        self.assertTrue(results[2, (2,)])
        self.assertFalse(results[2, (3,)])
        self.assertTrue(results[2, (12, 13)])
        self.assertNotIn((2, (2, 2)), results)
        self.assertNotIn((2, (0,)), results)

    def test_corrupt_logs(self):
        data = Path(__file__).with_name('evidence').joinpath('trial.log').read_text()
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'trial.log'
            for before, after in [
                ('result 2 [] 0 true', 'result 2 [] 0 false'),
                ('result 2 [2] 1 true', 'result 2 [2] 2 true'),
                ('result 2 [] 0 true', ''),
                ('result 2 [] 0 true', 'result 2 [] 0 true\nresult 2 [] 0 true'),
                ('time 2 0 direct 0', 'time 2 1 direct 0'),
            ]:
                with self.subTest(after=after):
                    self.assertIn(before, data)
                    path.write_text(data.replace(before, after, 1))
                    with self.assertRaises(ValueError), contextlib.redirect_stdout(io.StringIO()):
                        audit(path)


if __name__ == '__main__':
    unittest.main()
