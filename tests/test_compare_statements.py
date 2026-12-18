"""Unit checks for the comparator's jail profile and integrity ledger. No Lean or bwrap needed."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import compare_statements as cs  # noqa: E402


class JailProfile(unittest.TestCase):
    def setUp(self):
        with mock.patch.object(cs.Path, "is_dir", return_value=True):
            self.argv = cs.jail(["lake", "build", "M"], "/p", "/tc", readable=[("/p", "/p")],
                                writable=[("/out", "/p/.lake")], bwrap="/usr/bin/bwrap")
        self.options = self.argv[:self.argv.index("--")]

    def test_root_is_read_only_and_every_namespace_is_unshared(self):
        self.assertEqual(self.argv[:4], ["/usr/bin/bwrap", "--ro-bind", "/", "/"])
        for flag in ("--unshare-all", "--clearenv", "--die-with-parent", "--new-session"):
            self.assertIn(flag, self.options)
        self.assertNotIn("--share-net", self.options)

    def test_only_the_step_output_is_writable(self):
        writable = [self.options[i + 1:i + 3] for i, a in enumerate(self.options) if a == "--bind"]
        self.assertEqual(writable, [["/out", "/p/.lake"]])

    def test_home_and_temporary_directories_are_hidden_before_binds(self):
        covers = [self.options[i + 1] for i, a in enumerate(self.options) if a == "--tmpfs"]
        self.assertEqual(covers, ["/home", "/root", "/run/user", "/tmp"])
        last_cover = max(i for i, a in enumerate(self.options) if a == "--tmpfs")
        binds = [i for i, a in enumerate(self.options) if a in ("--bind", "--ro-bind") and i > 1]
        self.assertTrue(binds and min(binds) > last_cover)

    def test_environment_is_rebuilt_and_command_runs_last(self):
        env = {self.options[i + 1]: self.options[i + 2]
               for i, a in enumerate(self.options) if a == "--setenv"}
        self.assertEqual(env["HOME"], "/tmp/home")
        self.assertTrue(env["PATH"].startswith("/tc/bin:"))
        self.assertEqual(self.argv[self.argv.index("--") + 1:], ["lake", "build", "M"])


class IntegrityLedger(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.evidence = Path(self.temp.name)
        self.export = self.evidence / "challenge.ndjson"
        self.export.write_bytes(b"genuine")
        self.ledger = {self.export: cs.artifact(self.export, "challenge-export")}

    def tearDown(self):
        self.temp.cleanup()

    def journal(self):
        lines = (self.evidence / "commands.jsonl").read_text(encoding="utf8").splitlines()
        return json.loads(lines[-1])

    def test_unchanged_artifacts_pass_and_are_journaled(self):
        cs.verify_artifacts(self.ledger, self.evidence, "before comparison")
        record = self.journal()
        self.assertEqual((record["step"], record["ok"], record["changed"]),
                         ("integrity-check", True, {}))

    def test_rewritten_export_is_refused_naming_its_step(self):
        self.export.write_bytes(b"forged")
        with self.assertRaisesRegex(cs.IntegrityError,
                                    "before comparison failed: challenge.ndjson changed after "
                                    "challenge-export"):
            cs.verify_artifacts(self.ledger, self.evidence, "before comparison")
        record = self.journal()
        self.assertFalse(record["ok"])
        self.assertEqual(record["changed"]["challenge.ndjson"]["now"],
                         hashlib.sha256(b"forged").hexdigest())

    def test_deleted_export_is_refused(self):
        self.export.unlink()
        with self.assertRaisesRegex(cs.IntegrityError, "now None"):
            cs.verify_artifacts(self.ledger, None, "after comparison")


class SandboxRequired(unittest.TestCase):
    def test_refuses_to_run_without_bwrap(self):
        with tempfile.TemporaryDirectory() as empty:
            env = {"PATH": empty, **{k: os.environ[k] for k in ("SYSTEMROOT",) if k in os.environ}}
            result = subprocess.run([sys.executable, str(ROOT / "scripts/compare_statements.py")],
                                    cwd=empty, env=env, capture_output=True, text=True)
        self.assertEqual(result.returncode, 2)
        self.assertIn("bubblewrap (bwrap) is required", result.stderr)


if __name__ == "__main__":
    unittest.main()
