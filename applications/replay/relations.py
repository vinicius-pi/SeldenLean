from __future__ import annotations
from collections import Counter, defaultdict, deque
from fractions import Fraction
from typing import Any
import itertools
import math


def twin_reduce_digraph(
    edges: set[tuple[int, int]],
) -> dict[str, Any]:
    """
    Exact lossless twin reduction on directed graph `G = (V, E)`:
    Two vertices `u, v` with identical `(in_neighbors, out_neighbors)` and NO edge
    between them can always receive identical slot vectors without affecting
    feasibility or minimum slot count `K`.
    """
    verts = sorted({x for e in edges for x in e})
    in_n: dict[int, set[int]] = {v: set() for v in verts}
    out_n: dict[int, set[int]] = {v: set() for v in verts}
    for u, v in edges:
        out_n[u].add(v)
        in_n[v].add(u)

    sig_to_members: dict[tuple[tuple[int, ...], tuple[int, ...]], list[int]] = defaultdict(list)
    for v in verts:
        sig = (tuple(sorted(in_n[v])), tuple(sorted(out_n[v])))
        sig_to_members[sig].append(v)

    classes = sorted((sorted(ms) for ms in sig_to_members.values()), key=lambda ms: ms[0])
    v_to_cls: dict[int, int] = {}
    for cid, ms in enumerate(classes):
        for v in ms:
            v_to_cls[v] = cid

    red_edges = sorted({(v_to_cls[u], v_to_cls[v]) for u, v in edges})
    # Verify no self-loops in reduced graph unless raw had self-loop
    return {
        "raw_vertices": verts,
        "raw_edges": sorted(edges),
        "classes": classes,
        "v_to_cls": v_to_cls,
        "red_vertices": list(range(len(classes))),
        "red_edges": red_edges,
    }


def _are_slot_permutations(
    a1: dict[int, tuple[int, ...]],
    a2: dict[int, tuple[int, ...]],
    k_slots: int,
) -> bool:
    keys = sorted(a1.keys())
    if keys != sorted(a2.keys()):
        return False
    for perm in itertools.permutations(range(k_slots)):
        if all(tuple(a1[v][perm[k]] for k in range(k_slots)) == a2[v] for v in keys):
            return True
    return False


def _collect_mask_edges(
    mask_h: int,
    full_mask: int,
    buckets: dict[int, list[tuple[int, int, int, int, int]]],
) -> set[tuple[int, int]]:
    not_h = full_mask ^ mask_h
    edges: set[tuple[int, int]] = set()
    sub = mask_h
    while sub:
        entries = buckets.get(sub)
        if entries:
            for u, v, wi, _, _ in entries:
                if (wi & not_h) != 0:
                    edges.add((u, v))
        sub = (sub - 1) & mask_h
    return edges


def build_all_masks(n_factors: int) -> list[tuple[str, int, tuple[int, ...]]]:
    """Generate all 1 + C(n,1) + C(n,2) + C(n,3) masks (988 when n=18)."""
    masks: list[tuple[str, int, tuple[int, ...]]] = []
    masks.append(("full", 0, ()))  # All screen masks denote deleted IDs.
    for k, kind in ((1, "singleton"), (2, "pair"), (3, "triple")):
        for comb in itertools.combinations(range(n_factors), k):
            m = 0
            for idx in comb:
                m |= 1 << idx
            masks.append((kind, m, comb))
    return masks


def precompute_blocker_buckets(
    encoded: list[dict[str, Any]],
    n_factors: int,
    max_bits: int = 3,
) -> dict[int, list[tuple[int, int, int, int, int]]]:
    """
    Precompute Theorem B support blockers for all ordered pairs `(i, j)` (`i != j`, `w_i != 0`)
    bucketed by `b` for `1 <= b.bit_count() <= max_bits`.
    Each entry stores `(u, v, wi, same_outcome_flag, b)` using Theorem D strict-order
    orientation: `(u, v) = (j, i)` if `out_i == "plaintiff"` else `(i, j)`.
    """
    full_mask = (1 << n_factors) - 1
    buckets: dict[int, list[tuple[int, int, int, int, int]]] = defaultdict(list)
    n = len(encoded)
    for i in range(n):
        ci = encoded[i]
        wi = ci["ratio_mask"] if "ratio_mask" in ci else ci["w_mask"]
        if wi == 0:
            continue
        pi = ci["p_mask"]
        di = ci["d_mask"]
        oi = ci["outcome"]
        for j in range(n):
            if i == j:
                continue
            cj = encoded[j]
            if oi == "plaintiff":
                b = (wi & (full_mask ^ cj["p_mask"])) | (cj["d_mask"] & (full_mask ^ di))
                u, v = j, i
            else:
                b = (wi & (full_mask ^ cj["d_mask"])) | (cj["p_mask"] & (full_mask ^ pi))
                u, v = i, j
            if b != 0 and b.bit_count() <= max_bits:
                same = 1 if oi == cj["outcome"] else 0
                buckets[b].append((u, v, wi, same, b))
    return buckets


def _subset_masks(mask: int) -> list[int]:
    """All nonempty submasks `sub <= mask`."""
    out: list[int] = []
    sub = mask
    while sub:
        out.append(sub)
        sub = (sub - 1) & mask
    return out


def analyze_mask_obstructions(
    n_cases: int,
    mask_h: int,
    full_mask: int,
    buckets: dict[int, list[tuple[int, int, int, int, int]]],
) -> dict[str, Any]:
    """
    Stage S2 / Theorem J, K, K.1, L obstruction analysis for hiding mask `H`:
    - Collects directed strict-order edges `G_H` (`u -> v`) from all `(i, j)` with
      `b != 0`, `(b & ~H) == 0`, and `(w_i & ~H) != 0`.
    - Exact `|H|`-ID blocker (Theorem L): exists edge with `b == H`.
    - Merged ternary exclusion (bounded height <= 3): 3 Bellman-Ford passes yield
      `max(dist) >= 3` (detects any cycle OR directed path of length >= 3).
    - Also reports bidirected pairs (`u <-> v`), directed triangles, `K_4^<->`,
      and `K_8^<->` cliques on the bidirected subgraph of `G_H`.
    """
    not_h = full_mask ^ mask_h
    edges: set[tuple[int, int]] = set()
    has_exact_h_blocker = False
    min_b_size: int | None = None

    histogram = Counter()
    for sub in _subset_masks(mask_h):
        entries = buckets.get(sub)
        if not entries:
            continue
        sub_bits = sub.bit_count()
        for u, v, wi, _, b in entries:
            if (wi & not_h) != 0:
                histogram[b] += 1
                edges.add((u, v))
                if b == mask_h:
                    has_exact_h_blocker = True
                if min_b_size is None or sub_bits < min_b_size:
                    min_b_size = sub_bits

    # 3 Bellman-Ford relaxation passes for cycle or length >= 3 path
    dist = [0] * n_cases
    for _ in range(3):
        updated = False
        for u, v in edges:
            du = dist[u] + 1
            if du > dist[v]:
                dist[v] = du
                updated = True
        if not updated:
            break
    excludes_merged_ternary = any(d >= 3 for d in dist)

    # Bidirected pairs & triangles & K_4^<-> / K_8^<-> on G_H
    adj: dict[int, set[int]] = defaultdict(set)
    for u, v in edges:
        adj[u].add(v)

    bidir_adj: dict[int, set[int]] = defaultdict(set)
    bidirected_pairs = 0
    for u, v in edges:
        if u < v and u in adj.get(v, ()):
            bidirected_pairs += 1
            bidir_adj[u].add(v)
            bidir_adj[v].add(u)

    triangles = 0
    for u, nbrs in adj.items():
        for v in nbrs:
            if v <= u:
                continue
            for w in adj.get(v, ()):
                if w > u and u in adj.get(w, ()):
                    triangles += 1

    def has_bidir_clique(k: int) -> bool:
        cands = [v for v, ns in bidir_adj.items() if len(ns) >= k - 1]
        if len(cands) < k:
            return False
        cands.sort(key=lambda v: len(bidir_adj[v]), reverse=True)

        def dfs(pool: list[int], chosen: int) -> bool:
            if chosen == k:
                return True
            if chosen + len(pool) < k:
                return False
            for idx, v in enumerate(pool):
                ns = bidir_adj[v]
                nxt = [w for w in pool[idx + 1 :] if w in ns]
                if dfs(nxt, chosen + 1):
                    return True
            return False

        return dfs(cands, 0)

    bidir_triangles = sum(1 for u, ns in bidir_adj.items() for v in ns if u < v
                          for w in ns & bidir_adj[v] if v < w)
    has_k4 = has_bidir_clique(4)
    has_k8 = has_bidir_clique(8)

    return {
        "edge_count": len(edges),
        "excludes_merged_ternary": excludes_merged_ternary,
        "has_exact_h_blocker": has_exact_h_blocker,
        "min_blocker_size": min_b_size,
        "bidirected_pairs": bidirected_pairs,
        "triangles": bidir_triangles,
        "directed_cycles_3": triangles,
        "blocker_edge_counts_by_mask": dict(sorted(histogram.items())),
        "has_k4_bidirected": has_k4,
        "has_k8_bidirected": has_k8,
    }
