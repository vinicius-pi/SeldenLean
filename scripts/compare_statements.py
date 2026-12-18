"""Compare the 157 independently stated targets with the compiled solution.

Run with the pinned Lean toolchain on PATH. Temporary challenge sources never enter
the library checkout. By default every build and export of code under test runs in a
bubblewrap jail, and the comparator uses its normal Linux sandbox.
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
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
# Hidden behind empty tmpfs mounts in every jailed step, as in Lake's own comparator sandbox.
HIDDEN = ("/home", "/root", "/run/user", "/tmp")
NO_SANDBOX_WARNING = (
    "WARNING: --inadvisably-no-sandbox: builds, exports and the comparator run without "
    "bubblewrap. Code under test runs with your permissions and can read your files and "
    "rewrite the evidence; the integrity re-check catches only changes to recorded artifacts. "
    "Treat the result as a supplementary local check.")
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
    # Lake writes a missing manifest, and the jailed build cannot write the source tree.
    for path in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "PrecedentLean.lean"):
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


def jail(command, cwd, toolchain, readable=(), writable=(), bwrap="bwrap"):
    """Wrap `command` in bwrap: `/` read-only, no network, a cleared environment.

    The profile is the one Lake uses for its own comparator sandbox (Lake/CLI/Check.lean in
    Lean 4.35). /home, /root, /run/user and /tmp are hidden behind empty tmpfs mounts; /tmp and
    $HOME inside are private and vanish with the step. `readable` and `writable` hold
    (host path, path inside) pairs bound on top; no other host path is writable.
    """
    argv = [bwrap, "--ro-bind", "/", "/"]
    argv += [arg for path in HIDDEN if Path(path).is_dir() for arg in ("--tmpfs", path)]
    argv += ["--dir", "/tmp/home", "--dev", "/dev", "--proc", "/proc", "--clearenv",
             "--ro-bind", str(toolchain), str(toolchain)]
    for flag, mounts in (("--ro-bind", readable), ("--bind", writable)):
        for source, target in mounts:
            argv += [flag, str(source), str(target)]
    return argv + [
        "--setenv", "PATH", f"{toolchain}/bin:/usr/local/bin:/usr/bin:/bin",
        "--setenv", "HOME", "/tmp/home", "--setenv", "LEAN_ABORT_ON_PANIC", "1",
        "--unshare-all", "--die-with-parent", "--new-session", "--chdir", str(cwd),
        "--", *command]


@dataclass(frozen=True)
class Sandbox:
    bwrap: str
    toolchain: Path  # bound read-only: elan keeps toolchains under the hidden home directory
    steps: Path  # parent of each step's fresh output directory


def journal(evidence, record):
    with (evidence / "commands.jsonl").open("a", encoding="utf8", newline="\n") as stream:
        stream.write(json.dumps(record) + "\n")


def run_step(label, argv, cwd, evidence, stdout=None, sandbox="none"):
    if evidence is None:
        subprocess.run(argv, cwd=cwd, stdin=subprocess.DEVNULL, stdout=stdout, check=True)
        return
    log = evidence / (label + ".log")
    with log.open("wb") as stream:
        result = subprocess.run(argv, cwd=cwd, stdin=subprocess.DEVNULL,
                                stdout=stdout if stdout else stream, stderr=stream)
    journal(evidence, {"step": label, "argv": argv, "cwd": str(cwd), "sandbox": sandbox,
                       "exit_code": result.returncode, "log": log.name,
                       "log_sha256": sha256(log)})
    print(f"{label}: exit {result.returncode} ({log.name})", flush=True)
    result.check_returncode()


def export(kind, project, module, roots, target, evidence, sandbox):
    """Build and export `module`, and return the export's digest before any later step runs.

    Jailed, `project` is read-only. The build writes only a fresh directory mounted over
    `project/.lake`; the export writes only its stdout, which this process opened.
    """
    build = ["lake", "build", module]
    dump = ["lake", "env", "leanexport", module, "--", *roots]
    label = "none"
    if sandbox:
        lake = str(sandbox.toolchain / "bin" / "lake")
        output = sandbox.steps / (kind + "-build")
        output.mkdir()
        dot_lake = project / ".lake"
        dot_lake.mkdir(exist_ok=True)  # mount point only; its host contents stay hidden
        build = jail([lake, *build[1:]], project, sandbox.toolchain, bwrap=sandbox.bwrap,
                     readable=[(project, project)], writable=[(output, dot_lake)])
        dump = jail([lake, *dump[1:]], project, sandbox.toolchain, bwrap=sandbox.bwrap,
                    readable=[(project, project), (output, dot_lake)])
        label = "bwrap"
    run_step(kind + "-build", build, project, evidence, sandbox=label)
    with target.open("xb") as stream:
        run_step(kind + "-export", dump, project, evidence, stdout=stream, sandbox=label)
    return artifact(target, kind + "-export")


def artifact(path, step):
    return {"sha256": sha256(path), "bytes": path.stat().st_size, "recorded_after": step}


class IntegrityError(RuntimeError):
    pass


def verify_artifacts(artifacts, evidence, when):
    """Re-hash every recorded artifact and refuse if one changed after its own step."""
    changed = {}
    for path, record in artifacts.items():
        now = sha256(path) if path.is_file() else None
        if now != record["sha256"]:
            changed[path.name] = {"recorded_after": record["recorded_after"],
                                  "recorded": record["sha256"], "now": now}
    if evidence:
        journal(evidence, {"step": "integrity-check", "when": when, "ok": not changed,
                           "artifacts": sorted(p.name for p in artifacts), "changed": changed})
    if changed:
        raise IntegrityError(f"Integrity check {when} failed: " + "; ".join(
            f"{name} changed after {c['recorded_after']} (recorded {c['recorded']}, now {c['now']})"
            for name, c in changed.items()))
    print(f"integrity check {when}: {len(artifacts)} artifacts unchanged", flush=True)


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
    bwrap = None
    if args.inadvisably_no_sandbox:
        print(NO_SANDBOX_WARNING, file=sys.stderr, flush=True)
    else:
        bwrap = shutil.which("bwrap")
        if bwrap is None:
            parser.error("bubblewrap (bwrap) is required to jail builds and exports; "
                         "--inadvisably-no-sandbox runs a supplementary check without it")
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
        temporary = Path(directory)
        work, steps = temporary / "challenge", temporary / "steps"
        work.mkdir()
        steps.mkdir()
        output = evidence or temporary
        challenge = output / "challenge.ndjson"
        solution = output / "solution.ndjson"
        write_challenge(work, config)
        artifacts = {}
        if evidence:
            archive_challenge(work, evidence)
            source_zip = evidence / "challenge-source.zip"
            artifacts[source_zip] = artifact(source_zip, "challenge-archive")
            run_step("lean-version", ["lean", "--version"], ROOT, evidence)
            run_step("lake-version", ["lake", "--version"], ROOT, evidence)
        sandbox = None
        if bwrap:
            prefix = subprocess.run(["lean", "--print-prefix"], cwd=ROOT, capture_output=True,
                                    text=True, check=True).stdout.strip()
            sandbox = Sandbox(bwrap, Path(prefix).resolve(), steps)
            run_step("sandbox-preflight", jail(["/bin/true"], "/", sandbox.toolchain, bwrap=bwrap),
                     ROOT, evidence, sandbox="bwrap")
        # Each export is hashed as soon as its own step ends, before later code under test runs.
        artifacts[challenge] = export("challenge", work, config["challenge_module"], roots,
                                      challenge, evidence, sandbox)
        artifacts[solution] = export("solution", ROOT, config["solution_module"], roots,
                                     solution, evidence, sandbox)
        if evidence:
            git_info = git_provenance()
            if git_info.get("git_available") and git_info.get("dirty"):
                print("WARNING: git working tree is dirty; evidence provenance is not clean.",
                      file=sys.stderr)
            inputs = {name: sha256(ROOT / name) for name in (
                "lean-toolchain", "lakefile.toml", "lake-manifest.json",
                "scripts/compare_statements.py", "comparator.json",
                "PrecedentLeanTest/GameStatements.lean", "PrecedentLeanTest/PublicSpec.lean")}
            jailing = ({"mode": "bwrap", "bwrap": bwrap, "toolchain": str(sandbox.toolchain),
                        "jailed_steps": ["challenge-build", "challenge-export",
                                         "solution-build", "solution-export"]}
                       if sandbox else {"mode": "none", "flag": "--inadvisably-no-sandbox",
                                        "warning": NO_SANDBOX_WARNING})
            report = {"git": git_info, "inputs": inputs, "target_set_sha256": TARGET_SET_SHA256,
                      "theorem_names": config["theorem_names"], "sandbox": jailing,
                      "artifacts": {p.name: record for p, record in artifacts.items()}}
            (evidence / "exports.json").write_text(json.dumps(report, indent=2) + "\n",
                                                   encoding="utf8", newline="\n")
        verify_artifacts(artifacts, evidence, "before comparison")
        command = ["lake", "comparator", "--paranoid", "--config", "comparator.json",
                   "--challenge-from-export", str(challenge), "--solution-from-export", str(solution)]
        if args.inadvisably_no_sandbox:
            command.append("--inadvisably-no-sandbox")
        run_step("comparison", command, ROOT, evidence,
                 sandbox="none" if args.inadvisably_no_sandbox else "comparator")
        verify_artifacts(artifacts, evidence, "after comparison")
        if initial_git is not None and git_provenance() != initial_git:
            raise RuntimeError("Git checkout changed during comparison")


if __name__ == "__main__":
    main()
