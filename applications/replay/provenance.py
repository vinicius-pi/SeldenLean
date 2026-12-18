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


def spectrum_inputs(report):
    """Select the provenance map of a spectrum report in either layout.

    v0.3.0 and v0.3.1 write four files under local_inputs_sha256. Later reports write the full
    inventory under input_sha256. This only picks the layout. A verifier must still check the
    expected keys, each digest and the convention, and must not compare the two maps for equality.
    """
    current = "input_sha256" in report
    legacy = "local_inputs_sha256" in report
    if current == legacy:
        raise ValueError("expected exactly one spectrum provenance layout")
    return report["input_sha256" if current else "local_inputs_sha256"]


def report_fields():
    """The provenance keys both reports carry. Historical comparisons set exactly these aside."""
    return dict(input_sha256=input_sha256(input_files()), input_sha256_convention=CONVENTION)
