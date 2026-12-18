"""Regression checks for applications/reproduce.py against the pinned upstream dataset.

    git clone https://github.com/jamumford/ECHR_Article6_ADM_Ascribe.git ../article6-data
    python3 tests/e2e_replay.py ../article6-data        (a few seconds)

Without the dataset argument the run stops with a usage error; it does not skip.
"""
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

APPS = Path(__file__).resolve().parents[1] / "applications"
sys.path.insert(0, str(APPS))
from replay import corpus, cutoffs, spectrum  # noqa: E402

DATA = None  # set from the command line
# v0.3.0 (fa31d79) outputs. spectrum.json is unchanged byte for byte. For sensitivity.json the
# input bookkeeping fields are left out, as the applications README describes.
SPECTRUM_V030_SHA256 = "a70c1a8cc6263a5d4fcd2eb5a51d47bfd1008200e10c42d390a0c96c8d34f583"
SENSITIVITY_V030_CORE_SHA256 = "f106fa898d52384f8c20e43a623f3ef728c92971e8768c665cfde432f7bf6b28"
BOOKKEEPING = {"input_sha256", "input_sha256_convention"}


def core_sha256(report, drop):
    kept = {key: value for key, value in report.items() if key not in drop}
    text = json.dumps(kept, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(text.encode("utf8")).hexdigest()


class Replay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory()
        cls.output = Path(cls.temp.name) / "results"
        subprocess.run([sys.executable, str(APPS / "reproduce.py"), str(DATA), str(cls.output)],
                       check=True)
        cls.spectrum = json.loads((cls.output / "spectrum.json").read_bytes())
        cls.sensitivity = json.loads((cls.output / "sensitivity.json").read_bytes())

    @classmethod
    def tearDownClass(cls):
        cls.temp.cleanup()

    def test_spectrum_slices_equal_a_fresh_census_audit(self):
        census, _ = spectrum.load_census()
        _, slices = spectrum.census_audit(DATA, census)
        self.assertEqual(slices, spectrum.audit(DATA)["lean_slices"])

    def test_cutoffs_reuse_the_slices_instead_of_a_second_census_audit(self):
        first = spectrum.audit(DATA)
        with mock.patch.object(spectrum, "census_audit", side_effect=AssertionError("second run")):
            second = cutoffs.audit(DATA, first)
        self.assertEqual(core_sha256(json.loads(json.dumps(second)), BOOKKEEPING),
                         SENSITIVITY_V030_CORE_SHA256)

    def test_reports_match_v030(self):
        spectrum_bytes = (self.output / "spectrum.json").read_bytes()
        self.assertEqual(hashlib.sha256(spectrum_bytes).hexdigest(), SPECTRUM_V030_SHA256)
        self.assertEqual(core_sha256(self.sensitivity, BOOKKEEPING), SENSITIVITY_V030_CORE_SHA256)
        self.assertEqual(self.sensitivity["input_sha256"],
                         cutoffs.input_sha256(cutoffs.input_files()))

    def test_published_article6_numbers(self):
        expected = {"annotated": 695, "empty": 133, "minority_errors": 67}
        row = self.sensitivity["thresholds"]["3/4"]
        self.assertEqual({key: row[key] for key in expected}, expected)
        article6 = json.loads(subprocess.run([sys.executable, str(APPS / "article6.py"), str(DATA)],
                                             check=True, capture_output=True).stdout)
        self.assertEqual({key: article6["thresholds"]["3/4"][key] for key in expected}, expected)
        schema, raw, _ = corpus.load_real_echr_corpus(DATA)
        empty = Counter(q["outcome"] for q in corpus.encode_cases_at_tau(schema, raw, 75)
                        if q["annotated_inter"] and not q["p_mask"] and not q["d_mask"])
        self.assertEqual(sorted(empty.values()), [62, 71])


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    DATA = Path(sys.argv.pop(1)).resolve()
    unittest.main(verbosity=2)
