"""Rebuild both full audit tables from authenticated source blobs and frozen certificates."""
import argparse
import hashlib
import json
from pathlib import Path

from replay import cutoffs, spectrum

ROOT = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    parser.add_argument("output", type=Path, help="a new directory for this run")
    args = parser.parse_args()
    manifest = json.loads((ROOT / "article6-inputs.json").read_bytes())
    for name, wanted in manifest["files"].items():
        raw = spectrum.read_pinned_blob(args.repository, manifest["commit"], name)
        if hashlib.sha256(raw).hexdigest() != wanted:
            raise ValueError(f"Upstream hash mismatch: {name}")
    for name, wanted in json.loads((ROOT / "inputs/checksums.json").read_bytes()).items():
        if hashlib.sha256((ROOT / "inputs" / name).read_bytes()).hexdigest() != wanted:
            raise ValueError(f"Frozen input hash mismatch: {name}")
    first = spectrum.audit(args.repository)
    second = cutoffs.audit(args.repository, first)
    args.output.mkdir(parents=True, exist_ok=False)
    for name, result in (("spectrum", first), ("sensitivity", second)):
        path = args.output / (name + ".json")
        path.write_text(json.dumps(result, ensure_ascii=False, sort_keys=True, indent=2) + "\n",
                        encoding="utf8", newline="\n")
        print(name, hashlib.sha256(path.read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
