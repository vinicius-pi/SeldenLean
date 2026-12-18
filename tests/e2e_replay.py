"""Regression checks for applications/reproduce.py against the pinned upstream dataset.

    git clone https://github.com/jamumford/ECHR_Article6_ADM_Ascribe.git ../article6-data
    python3 tests/e2e_replay.py ../article6-data        (a few seconds)

Without the dataset argument the run stops with a usage error; it does not skip.
"""
from collections import Counter
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

APPS = Path(__file__).resolve().parents[1] / "applications"
sys.path.insert(0, str(APPS))
from replay import corpus, cutoffs, provenance, spectrum  # noqa: E402

DATA = None  # set from the command line
# v0.3.0 (fa31d79) outputs. Provenance is compared separately from the substantive fields.
# Both reports now record the full input inventory, so spectrum.json no longer matches v0.3.0
# byte for byte. SPECTRUM_V030_SHA256 is therefore checked on the v0.3.0 bytes rebuilt from the
# current substantive fields plus the four v0.3.0 provenance digests below (sources and inputs at
# fa31d79: spectrum.py is that tag's blob). Any substantive change still breaks the exact match.
SPECTRUM_V030_SHA256 = "a70c1a8cc6263a5d4fcd2eb5a51d47bfd1008200e10c42d390a0c96c8d34f583"
SPECTRUM_V030_CORE_SHA256 = "9ef0ff9110826608f4c05ec01b1096b294e590676108de3ebc301197c52eca24"
SPECTRUM_V030_LOCAL_INPUTS = {
    "inputs/hudoc-index.json": "3c9cfa18c07360f1673ec75eec453025567dd3e5d87b852d40abbadca9e717f8",
    "inputs/s3-census.json": "e36f22956dfcdb199793e2933913297bfb9a58da84b72b94900ff11cb8ad4f18",
    "inputs/triple-cores.json": "07943782d8406999fbe27b67c37911ea26725635b3c4bc5cfe34b84d8a4aa873",
    "replay/spectrum.py": "a6408b7c223fbfce0dd71c20383138b398bc39fc2720eb33f24ee0a118400b4e",
}
SENSITIVITY_V030_CORE_SHA256 = "f106fa898d52384f8c20e43a623f3ef728c92971e8768c665cfde432f7bf6b28"
PROVENANCE = {"input_sha256", "input_sha256_convention"}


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
        self.assertEqual(core_sha256(json.loads(json.dumps(second)), PROVENANCE),
                         SENSITIVITY_V030_CORE_SHA256)

    def test_substantive_fields_match_v030(self):
        self.assertEqual(core_sha256(self.spectrum, PROVENANCE), SPECTRUM_V030_CORE_SHA256)
        self.assertEqual(core_sha256(self.sensitivity, PROVENANCE), SENSITIVITY_V030_CORE_SHA256)

    def test_spectrum_rebuilds_the_v030_bytes_exactly(self):
        historical = {key: value for key, value in self.spectrum.items() if key not in PROVENANCE}
        historical["local_inputs_sha256"] = SPECTRUM_V030_LOCAL_INPUTS
        text = json.dumps(historical, ensure_ascii=False, sort_keys=True, indent=2) + "\n"
        written = json.dumps(self.spectrum, ensure_ascii=False, sort_keys=True, indent=2) + "\n"
        self.assertEqual((self.output / "spectrum.json").read_bytes(), written.encode("utf8"))
        self.assertEqual(hashlib.sha256(text.encode("utf8")).hexdigest(), SPECTRUM_V030_SHA256)

    def test_both_reports_record_the_same_complete_provenance(self):
        expected = provenance.report_fields()
        for report in (self.spectrum, self.sensitivity):
            self.assertEqual({key: report[key] for key in PROVENANCE}, expected)
            self.assertNotIn("local_inputs_sha256", report)
        self.assertEqual(set(expected["input_sha256"]),
                         {p.resolve().relative_to(APPS).as_posix() for p in provenance.input_files()})

    def test_a_change_to_a_previously_omitted_source_reaches_both_reports(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve() / "applications"
            shutil.copytree(APPS, root, ignore=shutil.ignore_patterns("__pycache__"))
            (root / "replay/relations.py").write_bytes(
                (root / "replay/relations.py").read_bytes() + b"# edited\n")
            with mock.patch.object(provenance, "ROOT", root):
                first = spectrum.audit(DATA)
                second = cutoffs.audit(DATA, first)
        for report in (first, second):
            changed = {name for name, value in report["input_sha256"].items()
                       if value != self.spectrum["input_sha256"][name]}
            self.assertEqual(changed, {"replay/relations.py"})
        self.assertEqual(first["input_sha256"], second["input_sha256"])
        self.assertEqual(core_sha256(first, PROVENANCE), SPECTRUM_V030_CORE_SHA256)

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
