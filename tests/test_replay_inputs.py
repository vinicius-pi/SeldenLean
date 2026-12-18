"""Input identity of the Article 6 replay reports. No upstream dataset needed."""
import hashlib
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest import mock

APPS = Path(__file__).resolve().parents[1] / "applications"
sys.path.insert(0, str(APPS))
from replay import census, corpus, cutoffs, provenance, s3, spectrum  # noqa: E402

# Sources that the v0.3.0 spectrum report left out of its four-file list.
OMITTED_FROM_SPECTRUM_V030 = ("replay/__init__.py", "replay/census.py", "replay/corpus.py",
                              "replay/cutoffs.py", "replay/dates.py", "replay/provenance.py",
                              "replay/relations.py", "replay/s3.py", "reproduce.py",
                              "inputs/checksums.json", "article6-inputs.json")


def sha(data):
    return hashlib.sha256(data).hexdigest()


class InputIdentity(unittest.TestCase):
    def test_every_source_that_shapes_the_reports_is_hashed(self):
        hashed = set(provenance.input_sha256(provenance.input_files()))
        for name in ("replay/relations.py", "replay/dates.py", "replay/census.py", "reproduce.py",
                     "replay/spectrum.py", "replay/cutoffs.py", "replay/provenance.py",
                     "inputs/s3-census.json", "inputs/checksums.json", "article6-inputs.json"):
            self.assertIn(name, hashed)
        loaded = {Path(module.__file__).resolve().relative_to(APPS).as_posix()
                  for name, module in list(sys.modules.items())
                  if name == "replay" or name.startswith("replay.")}
        self.assertLessEqual(loaded, hashed)

    def test_every_file_the_code_reads_is_in_the_inventory(self):
        hashed = set(provenance.input_sha256(provenance.input_files()))
        for path in (spectrum.HUDOC, spectrum.CENSUS, census.CENSUS, s3.CORE_PATH):
            self.assertIn(path.resolve().relative_to(APPS).as_posix(), hashed)

    def test_sources_are_hashed_as_exact_bytes(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            source = root / "replay" / "crlf.py"
            source.parent.mkdir()
            source.write_bytes(b"x = 1\r\n")
            with mock.patch.object(provenance, "ROOT", root):
                digests = provenance.input_sha256([source])
        self.assertEqual(digests, {"replay/crlf.py": sha(b"x = 1\r\n")})


class OmittedSourceChanges(unittest.TestCase):
    """Each file the v0.3.0 spectrum report ignored now moves the digests both reports record."""

    def fields(self, root):
        with mock.patch.object(provenance, "ROOT", root):
            return provenance.report_fields()

    def copy_tree(self, temp):
        root = Path(temp).resolve() / "applications"
        shutil.copytree(APPS, root, ignore=shutil.ignore_patterns("__pycache__"))
        return root

    def test_each_previously_omitted_file_changes_the_recorded_digests(self):
        with tempfile.TemporaryDirectory() as temp:
            root = self.copy_tree(temp)
            before = self.fields(root)["input_sha256"]
            for name in OMITTED_FROM_SPECTRUM_V030:
                with self.subTest(name=name):
                    path = root / name
                    original = path.read_bytes()
                    path.write_bytes(original + b"\n")
                    try:
                        after = self.fields(root)["input_sha256"]
                    finally:
                        path.write_bytes(original)
                    self.assertEqual({k for k in after if after[k] != before[k]}, {name})
                    self.assertEqual(after[name], sha(original + b"\n"))

    def test_new_modules_and_bundled_inputs_are_covered_by_location(self):
        with tempfile.TemporaryDirectory() as temp:
            root = self.copy_tree(temp)
            (root / "replay" / "extra.py").write_bytes(b"y = 2\n")
            (root / "inputs" / "extra.json").write_bytes(b"{}\n")
            digests = self.fields(root)["input_sha256"]
        self.assertEqual(digests["replay/extra.py"], sha(b"y = 2\n"))
        self.assertEqual(digests["inputs/extra.json"], sha(b"{}\n"))

    def test_article6_stays_an_independent_check_outside_the_inventory(self):
        self.assertNotIn("article6.py", provenance.input_sha256(provenance.input_files()))
        sources = "".join(p.read_text(encoding="utf8") for p in (APPS / "replay").glob("*.py"))
        self.assertNotRegex(sources, r"(?m)^\s*(import|from)\s+\.*article6")


class SpectrumLayouts(unittest.TestCase):
    legacy = {"schema": 1, "local_inputs_sha256": {"replay/spectrum.py": "a" * 64}}
    current = {"schema": 1, "input_sha256": {"replay/spectrum.py": "b" * 64},
               "input_sha256_convention": provenance.CONVENTION}

    def test_the_reader_selects_exactly_one_layout(self):
        self.assertEqual(provenance.spectrum_inputs(self.legacy), {"replay/spectrum.py": "a" * 64})
        self.assertEqual(provenance.spectrum_inputs(self.current), {"replay/spectrum.py": "b" * 64})
        for report in ({"schema": 1}, {**self.legacy, **self.current}):
            with self.assertRaises(ValueError):
                provenance.spectrum_inputs(report)

    def test_the_current_writer_uses_the_current_layout_only(self):
        fields = provenance.report_fields()
        self.assertEqual(set(fields), {"input_sha256", "input_sha256_convention"})
        self.assertEqual(provenance.spectrum_inputs({"schema": 1, **fields}), fields["input_sha256"])


class ManifestCoverage(unittest.TestCase):
    """The two input manifests are plain files. Their trust anchor is the repository revision,
    and both reports now record their digests. These checks tie their contents to the code."""

    def test_checksums_cover_exactly_the_bundled_inputs(self):
        inputs = APPS / "inputs"
        listed = json.loads((inputs / "checksums.json").read_bytes())
        bundled = {p.name for p in inputs.glob("*.json")} - {"checksums.json"}
        self.assertEqual(set(listed), bundled)
        for name, wanted in listed.items():
            self.assertEqual(sha((inputs / name).read_bytes()), wanted, name)
        self.assertEqual(listed["s3-census.json"], census.CENSUS_SHA)

    def test_article6_manifest_agrees_with_the_pinned_code_constants(self):
        manifest = json.loads((APPS / "article6-inputs.json").read_bytes())
        self.assertEqual(manifest["commit"], corpus.PINNED_COMMIT)
        self.assertEqual(manifest["files"]["LICENSE"], corpus.EXPECTED_LICENSE_SHA256)
        combined = sha(json.dumps(manifest["files"], sort_keys=True, separators=(",", ":")).encode())
        self.assertEqual(combined, cutoffs.CORPUS_MANIFEST_SHA256)


if __name__ == "__main__":
    unittest.main()
