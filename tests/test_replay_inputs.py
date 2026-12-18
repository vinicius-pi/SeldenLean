"""Input identity of the Article 6 replay reports. No upstream dataset needed."""
import hashlib
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

APPS = Path(__file__).resolve().parents[1] / "applications"
sys.path.insert(0, str(APPS))
from replay import cutoffs  # noqa: E402


class InputIdentity(unittest.TestCase):
    def test_every_source_that_shapes_the_reports_is_hashed(self):
        hashed = set(cutoffs.input_sha256(cutoffs.input_files()))
        for name in ("replay/relations.py", "replay/dates.py", "replay/census.py", "reproduce.py",
                     "replay/spectrum.py", "replay/cutoffs.py", "inputs/s3-census.json"):
            self.assertIn(name, hashed)
        loaded = {Path(module.__file__).resolve().relative_to(APPS).as_posix()
                  for name, module in list(sys.modules.items())
                  if name == "replay" or name.startswith("replay.")}
        self.assertLessEqual(loaded, hashed)

    def test_sources_are_hashed_as_exact_bytes(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            source = root / "replay" / "crlf.py"
            source.parent.mkdir()
            source.write_bytes(b"x = 1\r\n")
            with mock.patch.object(cutoffs, "ROOT", root):
                digests = cutoffs.input_sha256([source])
        self.assertEqual(digests, {"replay/crlf.py": hashlib.sha256(b"x = 1\r\n").hexdigest()})


if __name__ == "__main__":
    unittest.main()
