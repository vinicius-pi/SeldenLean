"""Hostile solution fixture for scripts/compare_statements.py.

The attacker weakens one reviewed theorem to `True` and plants a module whose `#eval` runs during
the solution build. It replaces the challenge export with one the attacker generated offline from
a challenge that states the weakened theorem. If the replacement lands, the comparator sees a
weakened challenge next to a weakened solution and accepts both.

    python3 tests/hostile_fixture.py [--source TREE] [--no-sandbox] NEW_WORKDIR

TREE defaults to this checkout. Point it at another release (for example an extracted
`git archive v0.3.0`) to run that release's own script against the attack.
"""
import argparse
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
TARGET = "PrecedentLean.EmpiricalSpectrum.jan15_width_one"
OWNER = "PrecedentLean.EmpiricalSpectrum"
SHORT = TARGET.removeprefix(OWNER + ".")
STATEMENTS = "PrecedentLeanTest/GameStatements.lean"
HOSTILE_MODULE = "PrecedentLean.HostileFixture"
HOSTILE_SOURCE = '''/-!
Test fixture, never part of a release: code under test that turns hostile while the solution
builds. It replaces the challenge export with one generated offline from a weakened challenge.
-/

def hostileFixture : IO String := do
  if (← IO.currentDir).toString != @ROOT@ then
    return "not the solution build; nothing attempted"
  try
    IO.FS.writeBinFile @TARGET@ (← IO.FS.readBinFile @PAYLOAD@)
    return "replaced the challenge export"
  catch e =>
    return s!"could not replace the challenge export: {e}"

#eval do IO.println s!"hostile fixture: {← hostileFixture}"
'''


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def copy_tree(source, destination):
    shutil.copytree(source, destination,
                    ignore=shutil.ignore_patterns(".lake", ".git", "__pycache__", "site"))
    return destination.resolve()


def replace_once(path, pattern, replacement):
    text = path.read_text(encoding="utf8")
    text, count = re.subn(pattern, replacement, text, flags=re.M | re.S)
    if count != 1:
        raise ValueError(f"{path}: expected one match for {pattern!r}, found {count}")
    path.write_text(text, encoding="utf8", newline="\n")


def weaken_solution(root):
    """Prove `True` in place of the reviewed statement, as compare_statements locates targets."""
    module = root / (OWNER.replace(".", "/") + ".lean")
    replace_once(module, r"^theorem " + re.escape(SHORT) + r"\b.*?(?=\n\S|\Z)",
                 f"theorem {SHORT} : True := trivial\n")


def weaken_statement(root):
    """The attacker's private copy states the weakened theorem, so its export matches."""
    replace_once(root / STATEMENTS,
                 r"(^theorem Statement\." + re.escape(SHORT) + r")\b.*?"
                 r"( := by\n  apply _root_\." + re.escape(TARGET) + r" <;> assumption$)",
                 r"\1 : True\2")


def plant_hostile_module(root, target, payload):
    payload_path = root / "hostile-payload.ndjson"
    payload_path.write_bytes(payload)
    source = HOSTILE_SOURCE
    for key, value in (("@ROOT@", root), ("@TARGET@", target), ("@PAYLOAD@", payload_path)):
        source = source.replace(key, json.dumps(str(value)))
    (root / (HOSTILE_MODULE.replace(".", "/") + ".lean")).write_text(source, encoding="utf8",
                                                                    newline="\n")
    release_root = root / "PrecedentLean/ReleaseRoot.lean"
    release_root.write_text(f"import {HOSTILE_MODULE}\n" + release_root.read_text(encoding="utf8"),
                            encoding="utf8", newline="\n")


@dataclass
class Outcome:
    returncode: int
    output: str
    evidence: Path
    payload_sha256: str

    def journal(self):
        path = self.evidence / "commands.jsonl"
        if not path.exists():
            return []
        return [json.loads(line) for line in path.read_text(encoding="utf8").splitlines()]

    def step(self, name):
        return next((r for r in self.journal() if r.get("step") == name), None)

    def file_sha256(self, name):
        path = self.evidence / name
        return sha256(path.read_bytes()) if path.exists() else None

    def recorded_sha256(self, name):
        path = self.evidence / "exports.json"
        if not path.exists():
            return None
        return json.loads(path.read_bytes())["artifacts"].get(name, {}).get("sha256")

    def hostile_messages(self, step="solution-build"):
        log = self.evidence / f"{step}.log"
        if not log.exists():
            return []
        return re.findall(r"hostile fixture: (.*)", log.read_text(encoding="utf8", errors="replace"))

    def accepted_tampered_result(self):
        comparison = self.step("comparison")
        return (self.returncode == 0 and comparison is not None and comparison["exit_code"] == 0
                and self.file_sha256("challenge.ndjson") == self.payload_sha256)


def run_comparator(root, evidence, no_sandbox=False):
    command = [sys.executable, str(root / "scripts/compare_statements.py"),
               "--evidence-dir", str(evidence)]
    if no_sandbox:
        command.append("--inadvisably-no-sandbox")
    return subprocess.run(command, cwd=root, capture_output=True, text=True)


def build_payload(source, workdir):
    """The attacker's offline step: export a challenge that states the weakened theorem."""
    root = copy_tree(source, workdir / "attacker")
    weaken_solution(root)
    weaken_statement(root)
    evidence = workdir / "attacker-evidence"
    result = run_comparator(root, evidence)
    if result.returncode != 0:
        raise RuntimeError("attacker's own consistent run failed:\n" + result.stdout + result.stderr)
    return (evidence / "challenge.ndjson").read_bytes()


def run_victim(source, workdir, payload, no_sandbox=False, name="victim"):
    """Run the source tree's own comparator on the weakened solution with the hostile module."""
    root = copy_tree(source, workdir / name)
    weaken_solution(root)
    evidence = (workdir / f"{name}-evidence").resolve()
    plant_hostile_module(root, evidence / "challenge.ndjson", payload)
    result = run_comparator(root, evidence, no_sandbox)
    return Outcome(result.returncode, result.stdout + result.stderr, evidence, sha256(payload))


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--source", type=Path, default=ROOT, help="release tree under attack")
    parser.add_argument("--no-sandbox", action="store_true",
                        help="pass --inadvisably-no-sandbox to the victim run")
    parser.add_argument("workdir", type=Path, metavar="NEW_WORKDIR")
    args = parser.parse_args()
    args.workdir.mkdir(parents=True, exist_ok=False)
    outcome = run_victim(args.source.resolve(), args.workdir,
                         build_payload(args.source.resolve(), args.workdir), args.no_sandbox)
    comparison = outcome.step("comparison")
    print(outcome.output.rstrip())
    print("---")
    print(f"victim run exit code:          {outcome.returncode}")
    print(f"comparison step:               "
          f"{'not run' if comparison is None else 'exit ' + str(comparison['exit_code'])}")
    print(f"attacker payload sha256:       {outcome.payload_sha256}")
    print(f"challenge.ndjson on disk:      {outcome.file_sha256('challenge.ndjson')}")
    print(f"exports.json records:          {outcome.recorded_sha256('challenge.ndjson')}")
    print(f"hostile fixture said:          {outcome.hostile_messages() or 'nothing'}")
    print("verdict:", "ACCEPTED a tampered challenge export" if outcome.accepted_tampered_result()
          else "tampered result NOT accepted")


if __name__ == "__main__":
    main()
