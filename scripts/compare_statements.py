"""Compare the 157 independently stated targets with the compiled solution.

Run with the pinned Lean toolchain on PATH. Temporary challenge sources never enter
the library checkout. The comparator uses its normal Linux sandbox by default.
"""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PRIMITIVES = """Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List
eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
Quot Quot.mk Quot.lift Quot.ind""".split()
CONTRACT = re.compile(
    r"^-- Source module: ([\w.]+)\ntheorem Statement\.([\w.]+)\b(.*?) := by\n"
    r"  apply _root_\.([\w.]+) <;> assumption$", re.M | re.S
)


def write_challenge(destination, config):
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
            header = re.sub(r"\(privateData% " + owner + r" ([\w.]+)\)", r"\1", header)
            header = re.sub(r"\(privateRef% " + owner + r" ([\w.]+)\)",
                            lambda m: m[1].split(".")[-1], header)
            path = destination / (module.replace(".", "/") + ".lean")
            source = path.read_text(encoding="utf8")
            pattern = r"^theorem " + re.escape(short) + r"\b.*?(?=\n\S|\Z)"
            source, count = re.subn(pattern, lambda _: f"theorem {short}{header} := by sorry\n",
                                    source, flags=re.M | re.S)
            if count != 1:
                raise ValueError(f"{name}: expected one owner declaration, found {count}")
            path.write_text(source, encoding="utf8", newline="\n")
    if names != config["theorem_names"] or len(names) != len(set(names)) or len(names) != 157:
        raise ValueError("Statement portfolio does not match the reviewed inventory")
    root = destination / (config["challenge_module"].replace(".", "/") + ".lean")
    root.write_text("import PrecedentLean.ReleaseRoot\n", encoding="utf8", newline="\n")


def export(cwd, module, roots, target):
    subprocess.run(["lake", "build", module], cwd=cwd, check=True)
    with target.open("xb") as stream:
        subprocess.run(["lake", "env", "leanexport", module, "--", *roots],
                       cwd=cwd, stdout=stream, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inadvisably-no-sandbox", action="store_true",
                        help="local supplementary check on systems without bubblewrap")
    args = parser.parse_args()
    config = json.loads((ROOT / "comparator.json").read_bytes())
    roots = [*config["theorem_names"], *config["permitted_axioms"], *PRIMITIVES]
    with tempfile.TemporaryDirectory(prefix="selden-comparison-") as directory:
        work = Path(directory)
        challenge = work / "challenge.ndjson"
        solution = work / "solution.ndjson"
        write_challenge(work, config)
        export(work, config["challenge_module"], roots, challenge)
        export(ROOT, config["solution_module"], roots, solution)
        command = ["lake", "comparator", "--paranoid", "--config", "comparator.json",
                   "--challenge-from-export", str(challenge), "--solution-from-export", str(solution)]
        if args.inadvisably_no_sandbox:
            command.append("--inadvisably-no-sandbox")
        subprocess.run(command, cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
