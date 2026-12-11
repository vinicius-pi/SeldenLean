"""Compare the 157 independently stated targets with the compiled solution.

Run with the pinned Lean toolchain on PATH. Temporary challenge sources never enter
the library checkout. The comparator uses its normal Linux sandbox by default.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
PRIMITIVES = """Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List
eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
Quot Quot.mk Quot.lift Quot.ind""".split()
CONTRACT = re.compile(
    r"^-- Source module: ([\w.]+)\ntheorem Statement\.([\w.]+)\b(.*?) := by\n"
    r"  apply _root_\.([\w.]+) <;> assumption$", re.M | re.S
)


# SHA-256 of the sorted, LF-terminated names in the reviewed portfolio.
TARGET_SET_SHA256 = "3091177dca8d6b2642351633731d3744dd17bb1fd5065b7755c63416816ca9e8"


def check_inventory(names):
    if len(names) != 157 or len(set(names)) != len(names):
        raise ValueError("Expected 157 distinct reviewed targets")
    payload = "".join(name + "\n" for name in sorted(names)).encode()
    if hashlib.sha256(payload).hexdigest() != TARGET_SET_SHA256:
        raise ValueError("Declaration names differ from the reviewed portfolio")


def write_challenge(destination, config):
    check_inventory(config["theorem_names"])
    shutil.copytree(ROOT / "PrecedentLean", destination / "PrecedentLean")
    for path in ("lakefile.toml", "lean-toolchain", "PrecedentLean.lean"):
        shutil.copyfile(ROOT / path, destination / path)
    names = []
    for spec in ("GameStatements", "PublicSpec"):
        text = (ROOT / "PrecedentLeanTest" / f"{spec}.lean").read_text(encoding="utf8")
        for module, short, header, name in CONTRACT.findall(text):
            if not name.endswith("." + short):
                raise ValueError(f"Mismatched target {name}")
            names.append(name)
            owner = re.escape(module)
            header = re.sub(r"\(privateRef% " + owner + r" ([\w.]+)\)",
                            lambda m: m[1].removeprefix(module + "."), header)
            path = destination / (module.replace(".", "/") + ".lean")
            source = path.read_text(encoding="utf8")
            pattern = r"^theorem " + re.escape(short) + r"\b.*?(?=\n\S|\Z)"
            source, count = re.subn(pattern, lambda _: f"theorem {short}{header} := by sorry\n",
                                    source, flags=re.M | re.S)
            if count != 1:
                raise ValueError(f"{name}: expected one owner declaration, found {count}")
            path.write_text(source, encoding="utf8", newline="\n")
    if names != config["theorem_names"]:
        raise ValueError("Statement portfolio does not match the reviewed inventory")
    root = destination / (config["challenge_module"].replace(".", "/") + ".lean")
    root.write_text("import PrecedentLean.ReleaseRoot\n", encoding="utf8", newline="\n")


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def git_provenance():
    if not (ROOT / ".git").exists():
        return {"git_available": False}
    try:
        head = subprocess.run(
            ["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True, check=True
        ).stdout.strip()
        tree = subprocess.run(
            ["git", "rev-parse", "HEAD^{tree}"], cwd=ROOT, capture_output=True, text=True, check=True
        ).stdout.strip()
        status = subprocess.run(
            ["git", "status", "--porcelain"], cwd=ROOT, capture_output=True, text=True, check=True
        ).stdout
    except (OSError, subprocess.CalledProcessError):
        return {"git_available": False}
    return {
        "git_available": True,
        "head": head,
        "tree": tree,
        "dirty": bool(status.strip()),
    }


def run_step(label, argv, cwd, evidence, stdout=None):
    if evidence is None:
        subprocess.run(argv, cwd=cwd, stdout=stdout, check=True)
        return
    log = evidence / (label + ".log")
    with log.open("wb") as stream:
        result = subprocess.run(argv, cwd=cwd, stdout=stdout if stdout else stream, stderr=stream)
    record = {"step": label, "argv": argv, "cwd": str(cwd), "exit_code": result.returncode,
              "log": log.name, "log_sha256": sha256(log)}
    with (evidence / "commands.jsonl").open("a", encoding="utf8", newline="\n") as journal:
        journal.write(json.dumps(record) + "\n")
    print(f"{label}: exit {result.returncode} ({log.name})", flush=True)
    result.check_returncode()


def export(kind, cwd, module, roots, target, evidence):
    run_step(kind + "-build", ["lake", "build", module], cwd, evidence)
    with target.open("xb") as stream:
        run_step(kind + "-export", ["lake", "env", "leanexport", module, "--", *roots],
                 cwd, evidence, stdout=stream)


def archive_challenge(work, evidence):
    target = evidence / "challenge-source.zip"
    with zipfile.ZipFile(target, "x", zipfile.ZIP_DEFLATED) as archive:
        for path in sorted(work.rglob("*")):
            if path.is_file():
                archive.write(path, path.relative_to(work))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inadvisably-no-sandbox", action="store_true",
                        help="local supplementary check on systems without bubblewrap")
    parser.add_argument("--evidence-dir", type=Path, metavar="NEW_DIRECTORY",
                        help="retain challenge sources, raw exports, commands, logs and hashes")
    parser.add_argument("--require-clean", action="store_true",
                        help="require the same clean Git checkout before and after comparison")
    args = parser.parse_args()
    initial_git = git_provenance() if args.require_clean else None
    if initial_git is not None and (not initial_git.get("git_available") or initial_git.get("dirty")):
        parser.error("--require-clean needs a clean Git checkout")
    evidence = args.evidence_dir.resolve() if args.evidence_dir else None
    if evidence:
        if evidence.is_relative_to(ROOT):
            parser.error("--evidence-dir must be outside the source checkout")
        evidence.mkdir(parents=True, exist_ok=False)
    config = json.loads((ROOT / "comparator.json").read_bytes())
    roots = [*config["theorem_names"], *config["permitted_axioms"], *PRIMITIVES]
    with tempfile.TemporaryDirectory(prefix="selden-comparison-") as directory:
        work = Path(directory)
        output = evidence or work
        challenge = output / "challenge.ndjson"
        solution = output / "solution.ndjson"
        write_challenge(work, config)
        if evidence:
            archive_challenge(work, evidence)
            run_step("lean-version", ["lean", "--version"], ROOT, evidence)
            run_step("lake-version", ["lake", "--version"], ROOT, evidence)
        export("challenge", work, config["challenge_module"], roots, challenge, evidence)
        export("solution", ROOT, config["solution_module"], roots, solution, evidence)
        if evidence:
            git_info = git_provenance()
            if git_info.get("git_available") and git_info.get("dirty"):
                print("WARNING: git working tree is dirty; evidence provenance is not clean.",
                      file=sys.stderr)
            inputs = {name: sha256(ROOT / name) for name in (
                "lean-toolchain", "lakefile.toml", "scripts/compare_statements.py", "comparator.json",
                "PrecedentLeanTest/GameStatements.lean", "PrecedentLeanTest/PublicSpec.lean")}
            artifacts = {p.name: {"sha256": sha256(p), "bytes": p.stat().st_size}
                         for p in (evidence / "challenge-source.zip", challenge, solution)}
            report = {"git": git_info, "inputs": inputs, "target_set_sha256": TARGET_SET_SHA256,
                      "theorem_names": config["theorem_names"], "artifacts": artifacts}
            (evidence / "exports.json").write_text(json.dumps(report, indent=2) + "\n",
                                                   encoding="utf8", newline="\n")
        command = ["lake", "comparator", "--paranoid", "--config", "comparator.json",
                   "--challenge-from-export", str(challenge), "--solution-from-export", str(solution)]
        if args.inadvisably_no_sandbox:
            command.append("--inadvisably-no-sandbox")
        run_step("comparison", command, ROOT, evidence)
        if initial_git is not None and git_provenance() != initial_git:
            raise RuntimeError("Git checkout changed during comparison")


if __name__ == "__main__":
    main()
