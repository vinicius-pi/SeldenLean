"""The one definition of the local files that shape the replay reports, and their identities."""
from hashlib import sha256
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
CONVENTION = ("SHA-256 of exact file bytes, as checked out (the repository uses LF), for every local "
              "file that shapes either report: the replay package, its driver, the bundled inputs and "
              "the two input manifests. Upstream data blobs are listed separately.")


def input_files():
    """Replay package, driver, every bundled JSON input and the input manifests.

    A new module or bundled input is covered by its location. article6.py is deliberately absent:
    the replay never imports it, and it stays an independent check of the same numbers.
    """
    return sorted({*(ROOT / "replay").glob("*.py"), ROOT / "reproduce.py",
                   *(ROOT / "inputs").glob("*.json"), ROOT / "article6-inputs.json"})


def input_sha256(paths):
    return {p.resolve().relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest() for p in paths}


def report_fields():
    """The provenance keys both reports carry. Historical comparisons set exactly these aside."""
    return dict(input_sha256=input_sha256(input_files()), input_sha256_convention=CONVENTION)
