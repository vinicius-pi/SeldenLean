from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
import hashlib
import json
from . import relations as rel
from .corpus import load_real_echr_corpus, encode_cases_at_tau


ROOT = Path(__file__).resolve().parents[1]


CORE_PATH = ROOT / "inputs/triple-cores.json"


TAU_PCT = 75


def sha256_json(value):
    encoded = json.dumps(value, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def raw_graph_hash(edges, ids):
    return sha256_json(sorted((ids[u], ids[v]) for u, v in edges))


def finite_sat(edges, k):
    """Exhaust a small raw subgraph over all ternary assignments."""
    if any(u == v for u, v in edges):
        return False
    vertices = sorted({v for edge in edges for v in edge})
    vectors = tuple(product((-1, 0, 1), repeat=k))
    outgoing = defaultdict(set)
    incoming = defaultdict(set)
    for u, v in edges:
        outgoing[u].add(v)
        incoming[v].add(u)
    allowed = {
        x: {y for y in vectors if any(a < b for a, b in zip(x, y))}
        for x in vectors
    }

    def search(domains):
        if not domains:
            return True
        v = min(domains, key=lambda u: (len(domains[u]), -len(outgoing[u] | incoming[u]), u))
        for x in domains[v]:
            remaining = {}
            for u, choices in domains.items():
                if u == v:
                    continue
                surviving = [
                    y for y in choices
                    if (u not in outgoing[v] or y in allowed[x])
                    and (u not in incoming[v] or x in allowed[y])
                ]
                if not surviving:
                    break
                remaining[u] = surviving
            else:
                if search(remaining):
                    return True
        return False

    return search(dict.fromkeys(vertices, vectors))


def census_inputs(repo_dir):
    schema, cases, provenance = load_real_echr_corpus(repo_dir=repo_dir)
    encoded = encode_cases_at_tau(schema, cases, TAU_PCT)
    ids = [row["case_id"] for row in encoded]
    n_factors = len(schema.intermediates)
    full = (1 << n_factors) - 1
    buckets = rel.precompute_blocker_buckets(encoded, n_factors, max_bits=3)
    cores = json.loads(CORE_PATH.read_bytes())
    masks = []
    for kind, mask, bits in rel.build_all_masks(n_factors):
        if kind == "pair":
            obs = rel.analyze_mask_obstructions(len(encoded), mask, full, buckets)
            if obs["excludes_merged_ternary"]:
                masks.append((mask, bits, 2))
        elif kind == "triple" and str(mask) in cores:
            masks.append((mask, bits, 3))
    return schema, provenance, ids, full, buckets, cores, masks
