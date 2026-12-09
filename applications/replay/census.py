from pathlib import Path
import json
import hashlib


ROOT = Path(__file__).resolve().parents[1]


CENSUS = ROOT / "inputs/s3-census.json"


CENSUS_SHA = "e36f22956dfcdb199793e2933913297bfb9a58da84b72b94900ff11cb8ad4f18"


def load_census():
    data = CENSUS.read_bytes()
    if hashlib.sha256(data).hexdigest() != CENSUS_SHA:
        raise ValueError("S3 census bytes differ from the frozen receipt")
    census = json.loads(data)
    pairs = [r for r in census["rows"] if r["mask_kind"] == "pair"]
    row = min(pairs, key=lambda r: (r["graph_stats"]["raw_edges"], r["mask"]))
    if row["mask"] != 2176 or len(pairs) != 118:
        raise ValueError("Prespecified smallest pair or eligible count changed")
    return census, row
