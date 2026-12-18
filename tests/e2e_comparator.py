"""End-to-end checks of the comparator jail. Needs Linux, bwrap and the pinned Lean toolchain.

    python3 tests/e2e_comparator.py        (about five minutes)

Every comparator run works on a fresh copy of this checkout, never on the checkout itself.
Without Linux, bwrap or Lean the module fails; it does not skip.
"""
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import compare_statements as cs  # noqa: E402
import hostile_fixture as hf  # noqa: E402

JAILED_STEPS = ("challenge-build", "challenge-export", "solution-build", "solution-export")


def setUpModule():
    missing = [tool for tool in ("bwrap", "lean", "lake") if shutil.which(tool) is None]
    if platform.system() != "Linux" or missing:
        raise RuntimeError(f"needs Linux with bwrap and Lean on PATH (missing: {missing})")


def toolchain():
    prefix = subprocess.run(["lean", "--print-prefix"], cwd=ROOT, capture_output=True, text=True,
                            check=True).stdout.strip()
    return Path(prefix).resolve()


class JailMechanics(unittest.TestCase):
    """Shell probes under the exact profile the jailed build steps use."""

    @classmethod
    def setUpClass(cls):
        cls.temp = Path(tempfile.mkdtemp(prefix="selden-jail-probe-")).resolve()
        cls.project, cls.output, cls.evidence = (cls.temp / n for n in ("project", "out", "evidence"))
        (cls.project / ".lake").mkdir(parents=True)
        (cls.project / "Source.lean").write_text("genuine\n")
        cls.output.mkdir()
        cls.evidence.mkdir()
        (cls.evidence / "challenge.ndjson").write_text("genuine\n")
        cls.toolchain = toolchain()

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.temp)

    def sh(self, script):
        argv = cs.jail(["/bin/sh", "-c", script], self.project, self.toolchain,
                       readable=[(self.project, self.project)],
                       writable=[(self.output, self.project / ".lake")], bwrap=shutil.which("bwrap"))
        return subprocess.run(argv, capture_output=True, text=True,
                              env={**os.environ, "SELDEN_SENTINEL": "leaked"})

    def test_step_output_directory_is_writable(self):
        self.assertEqual(self.sh("echo built > .lake/Source.olean").returncode, 0)
        self.assertEqual((self.output / "Source.olean").read_text(), "built\n")

    def test_project_sources_are_read_only(self):
        result = self.sh("echo forged > Source.lean")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Read-only file system", result.stderr)
        self.assertEqual((self.project / "Source.lean").read_text(), "genuine\n")

    def test_evidence_is_hidden_and_writes_vanish(self):
        target = self.evidence / "challenge.ndjson"
        result = self.sh(f"test ! -e '{self.evidence}' && mkdir -p '{self.evidence}' "
                         f"&& echo forged > '{target}'")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(target.read_text(), "genuine\n")

    def test_no_network_interface_but_loopback(self):
        result = self.sh("tail -n +3 /proc/net/dev")
        self.assertEqual({line.split(":")[0].strip() for line in result.stdout.splitlines()},
                         {"lo"})

    def test_environment_and_home_directory_are_replaced(self):
        home = Path(os.environ["HOME"]).resolve()
        result = self.sh(f'echo "$HOME|$SELDEN_SENTINEL"; ls -A "{home}"')
        lines = result.stdout.splitlines()
        self.assertEqual(lines[0], "/tmp/home|")
        visible = set(lines[1:])
        bound = set()
        if self.toolchain.is_relative_to(home):  # elan's toolchain is bound back read-only
            bound.add(self.toolchain.relative_to(home).parts[0])
        self.assertLessEqual(visible, bound)
        self.assertGreater(len(list(home.iterdir())), len(visible))


class Comparator(unittest.TestCase):
    """A positive control on a clean copy and the hostile fixture, jailed and unjailed."""

    @classmethod
    def setUpClass(cls):
        cls.workdir = Path(tempfile.mkdtemp(prefix="selden-e2e-")).resolve()
        # The attacker's own consistent run must pass, or the payload proves nothing.
        cls.payload = hf.build_payload(ROOT, cls.workdir)

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.workdir)

    def assert_steps(self, outcome, sandbox):
        for name in JAILED_STEPS:
            record = outcome.step(name)
            self.assertEqual((record["sandbox"], record["exit_code"]), (sandbox, 0), name)

    def test_clean_release_passes_jailed(self):
        root = hf.copy_tree(ROOT, self.workdir / "clean")
        evidence = self.workdir / "clean-evidence"
        result = hf.run_comparator(root, evidence)
        outcome = hf.Outcome(result.returncode, result.stdout + result.stderr, evidence, "")
        self.assertEqual(outcome.returncode, 0, outcome.output)
        self.assert_steps(outcome, "bwrap")
        self.assertEqual([r["ok"] for r in outcome.journal() if r["step"] == "integrity-check"],
                         [True, True])
        self.assertEqual(outcome.step("comparison")["exit_code"], 0)

    def test_jailed_hostile_solution_is_rejected_by_statement(self):
        outcome = hf.run_victim(ROOT, self.workdir, self.payload, name="jailed")
        self.assertNotEqual(outcome.returncode, 0, outcome.output)
        self.assertEqual(outcome.hostile_messages("challenge-build"),
                         ["not the solution build; nothing attempted"])
        [attempt] = outcome.hostile_messages("solution-build")
        self.assertTrue(attempt.startswith("could not replace the challenge export"), attempt)
        genuine = outcome.recorded_sha256("challenge.ndjson")
        self.assertEqual(outcome.file_sha256("challenge.ndjson"), genuine)
        self.assertNotEqual(genuine, outcome.payload_sha256)
        self.assert_steps(outcome, "bwrap")
        self.assertTrue(next(r for r in outcome.journal() if r["step"] == "integrity-check")["ok"])
        self.assertNotEqual(outcome.step("comparison")["exit_code"], 0)
        self.assertIn(f"theorem statement do not match: '{hf.TARGET}'",
                      (outcome.evidence / "comparison.log").read_text())

    def test_unjailed_tampering_is_refused_before_comparison(self):
        outcome = hf.run_victim(ROOT, self.workdir, self.payload, no_sandbox=True, name="unjailed")
        self.assertNotEqual(outcome.returncode, 0, outcome.output)
        self.assertIn(cs.NO_SANDBOX_WARNING, outcome.output)
        self.assertEqual(outcome.hostile_messages(), ["replaced the challenge export"])
        genuine = outcome.recorded_sha256("challenge.ndjson")
        self.assertIn("Integrity check before comparison failed: challenge.ndjson changed after "
                      f"challenge-export (recorded {genuine}, now {outcome.payload_sha256})",
                      outcome.output)
        [check] = [r for r in outcome.journal() if r["step"] == "integrity-check"]
        self.assertEqual((check["ok"], list(check["changed"])), (False, ["challenge.ndjson"]))
        self.assertIsNone(outcome.step("comparison"))
        self.assert_steps(outcome, "none")
        recorded = json.loads((outcome.evidence / "exports.json").read_bytes())["sandbox"]
        self.assertEqual((recorded["mode"], recorded["flag"]), ("none", "--inadvisably-no-sandbox"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
