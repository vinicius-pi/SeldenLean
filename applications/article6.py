"""Recompute the Article 6 signed-mask counts from the pinned upstream Git objects."""
import argparse
from collections import Counter
import csv
from fractions import Fraction
import hashlib
import io
import json
from pathlib import Path
import subprocess

MANIFEST = Path(__file__).with_name("article6-inputs.json")


def load_corpus(repo, manifest):
    blobs = {}
    for name, digest in manifest["files"].items():
        data = subprocess.check_output(["git", "-C", str(repo), "cat-file", "blob",
                                        f"{manifest['commit']}:{name}"])
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"Unexpected content for {name}")
        blobs[name] = data
    design = csv.DictReader(io.StringIO(blobs["art6_angelic_design.csv"].decode("utf-8-sig")))
    factors = [row["Factor"] for row in design if row["Type"] == "Intermediate"]
    if len(factors) != 18 or len(set(factors)) != 18:
        raise ValueError("Expected 18 distinct intermediate factors")
    cases = {}
    cutoffs = {Fraction(1, 2), Fraction(3, 5), Fraction(3, 4), Fraction(1)}
    for label, source in manifest["outcomes"].items():
        for line in blobs[source].splitlines():
            if not line.strip():
                continue
            ((case_id, votes),) = json.loads(line).items()
            if case_id in cases:
                raise ValueError(f"Duplicate case {case_id}")
            for triple in votes.values():
                total = sum(triple)
                if total:
                    cutoffs.update(Fraction(x, total) for x in triple)
            cases[case_id] = label, [votes[f] for f in factors]
    return cases, sorted(cutoffs)


def masks(votes, threshold):
    positive = negative = 0
    for i, (pos, neg, absent) in enumerate(votes):
        if pos == neg or max(pos, neg) * threshold.denominator < threshold.numerator * (pos + neg + absent):
            continue
        if pos > neg:
            positive |= 1 << i
        else:
            negative |= 1 << i
    return positive, negative


def report(repo):
    manifest = json.loads(MANIFEST.read_bytes())
    cases, cutoffs = load_corpus(repo, manifest)
    annotated = {key: row for key, row in cases.items() if any(sum(v) for v in row[1])}
    table = {}
    represented = Counter({key: 0 for key in annotated})
    for threshold in cutoffs:
        groups = {"non_violation": Counter(), "violation": Counter()}
        coverage = Counter()
        for key, (label, votes) in annotated.items():
            p, d = masks(votes, threshold)
            groups[label][p, d] += 1
            coverage[bool(p) + bool(d)] += 1
            if threshold in (Fraction(1, 2), Fraction(3, 4), Fraction(1)):
                represented[key] += bool(p if label == "non_violation" else d)
        non, vio = groups["non_violation"], groups["violation"]
        # The non-violation label uses positive winning factors in this encoding.
        conflicts = sum(nx * ny for (p, d), nx in non.items() for (pp, dd), ny in vio.items()
                        if p and dd and not (p & ~pp) and not (dd & ~d))
        table[str(threshold)] = {
            "annotated": len(annotated), "conflicts": conflicts, "empty": coverage[0],
            "one_sided": coverage[1], "two_sided": coverage[2],
            "winning_ratio": sum(n for (p, _), n in non.items() if p)
                             + sum(n for (_, d), n in vio.items() if d),
            "minority_errors": sum((non & vio).values()),
        }
    return {"records": len(cases), "thresholds": table,
            "valid_reading_counts": dict(sorted(Counter(represented.values()).items()))}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path, help="local clone of the pinned Article 6 dataset")
    args = parser.parse_args()
    print(json.dumps(report(args.repository), indent=2))
