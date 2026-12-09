from __future__ import annotations
from dataclasses import dataclass
from pathlib import Path
from typing import Any
import csv
import hashlib
import io
import json
import subprocess


PINNED_COMMIT = "786da0935e9d996edf5d33188ea5be9ea5b204ce"


EXPECTED_LICENSE_SHA256 = "a2010f343487d3f7618affe54f789f5487602331c0a8d03f49e9a7c547cf0499"


@dataclass(frozen=True)
class AngelicSchema:
    issues: list[str]
    intermediates: list[str]
    leaves: list[str]
    inter_to_issue: dict[str, str]
    issue_to_inters: dict[str, list[str]]
    leaf_to_inter: dict[str, str]


@dataclass(frozen=True)
class CaseRecord:
    case_id: str
    outcome: str  # "plaintiff" (non-violation) or "defendant" (violation)
    votes: dict[str, tuple[int, int, int]]
    annotated_inter: bool
    n_votes: int
    n_votes_min: int
    n_votes_uniform: bool


def read_pinned_blob(
    repo_dir: Path,
    commit: str,
    rel_path: str,
    allow_dir_fallback: bool = False,
) -> bytes:
    """Read an exact file from a pinned Git commit blob via `git cat-file`."""
    git_dir = repo_dir / ".git"
    if git_dir.exists():
        return subprocess.check_output(
            ["git", "-C", str(repo_dir), "cat-file", "blob", f"{commit}:{rel_path}"],
        )
    # Also support bare git repos where HEAD exists directly inside repo_dir
    if (repo_dir / "HEAD").exists() and (repo_dir / "objects").exists():
        return subprocess.check_output(
            ["git", "-C", str(repo_dir), "cat-file", "blob", f"{commit}:{rel_path}"],
        )
    if allow_dir_fallback:
        return (repo_dir / rel_path).read_bytes()
    raise FileNotFoundError(
        f"Git repository not found at {repo_dir} for pinned commit {commit}; refusing unpinned read."
    )


def verify_license(license_bytes: bytes) -> dict[str, Any]:
    sha = hashlib.sha256(license_bytes).hexdigest()
    text = license_bytes.decode("utf-8", errors="replace")
    if "CC0 1.0 Universal" not in text:
        raise ValueError("LICENSE does not contain expected 'CC0 1.0 Universal' text.")
    if sha != EXPECTED_LICENSE_SHA256:
        raise ValueError(
            f"LICENSE SHA-256 mismatch: expected {EXPECTED_LICENSE_SHA256}, got {sha}"
        )
    return {"license": "CC0-1.0", "license_sha256": sha}


def _extract_case_id_and_votes(obj: dict[str, Any]) -> tuple[str, dict[str, tuple[int, int, int]]]:
    # Support:
    # 1) {"case_id": "...", "Factor": [p, n, u], ...}
    # 2) {"id": "...", "stats": {"Factor": [p, n, u], ...}}
    # 3) {"<case_id>": {"Factor": [p, n, u], ...}}
    if len(obj) == 1:
        only_k, only_v = next(iter(obj.items()))
        if isinstance(only_v, dict):
            return str(only_k), _extract_triples(only_v)

    case_id: str | None = None
    for id_key in ("case_id", "id", "doc_id", "itemid", "app_id", "name"):
        if id_key in obj and not isinstance(obj[id_key], (dict, list)):
            case_id = str(obj[id_key])
            break

    for nested_key in ("stats", "votes", "factors"):
        if nested_key in obj and isinstance(obj[nested_key], dict):
            if case_id is None:
                raise ValueError(f"JSONL record missing case_id alongside {nested_key!r}")
            return case_id, _extract_triples(obj[nested_key])

    # Check any nested dict containing 3-element vote triples
    for k, v in obj.items():
        if isinstance(v, dict):
            nested_triples = _extract_triples(v)
            if nested_triples:
                return case_id or str(k), nested_triples

    triples = _extract_triples(obj)
    if case_id is None:
        # Fallback: sole scalar string field not a triple
        for k, v in obj.items():
            if isinstance(v, str):
                case_id = v
                break
    if case_id is None:
        raise ValueError(f"Unable to locate case_id in JSONL record keys: {list(obj.keys())[:8]}")
    return case_id, triples


def _extract_triples(mapping: dict[str, Any]) -> dict[str, tuple[int, int, int]]:
    out: dict[str, tuple[int, int, int]] = {}
    for k, v in mapping.items():
        if isinstance(v, dict) and set(v) == {"pos", "neg", "none"}:
            v = [v[k] for k in ("pos", "neg", "none")]
        if isinstance(v, (list, tuple)):
            if len(v) != 3 or any(type(x) is not int or x < 0 for x in v):
                raise ValueError(f"Invalid votes for {k!r}")
            out[k] = tuple(v)
    return out


def unique_keys(items):
    out = {}
    seen = set()
    for key, value in items:
        if key.strip() in seen:
            raise ValueError(f"Duplicate or colliding key {key!r}")
        seen.add(key.strip())
        out[key] = value
    return out


def parse_jsonl_records(raw_bytes: bytes) -> list[tuple[str, dict[str, tuple[int, int, int]]]]:
    text = raw_bytes.decode("utf-8-sig")
    rows: list[tuple[str, dict[str, tuple[int, int, int]]]] = []
    for line in text.splitlines():
        if not line.strip():
            continue
        obj = json.loads(line, object_pairs_hook=unique_keys)
        if not isinstance(obj, dict):
            raise ValueError("Expected JSON object per JSONL line.")
        cid, votes = _extract_case_id_and_votes(obj)
        if not cid.strip() or not votes:
            raise ValueError("Missing ID or vote mapping")
        rows.append((cid, votes))
    return rows


def parse_angelic_csv(csv_bytes: bytes, jsonl_factor_keys: set[str]) -> AngelicSchema:
    """
    Parse `art6_angelic_design.csv` (`utf-8-sig`) preserving exact factor names
    such as `"Access to Court "` (with trailing space).
    """
    text = csv_bytes.decode("utf-8-sig")
    reader = csv.reader(io.StringIO(text))
    raw_rows = [row for row in reader if any(cell.strip() != "" for cell in row)]
    if not raw_rows:
        raise ValueError("Empty art6_angelic_design.csv")

    header = raw_rows[0]
    unique_keys((k, None) for k in header if k.strip())
    header_norm = [c.strip().lower() for c in header]

    # Case A: explicit node_id / parent_id / kind schema (as in offline fixture)
    if "node_id" in header_norm and "parent_id" in header_norm:
        idx_nid = header_norm.index("node_id")
        idx_pid = header_norm.index("parent_id")
        idx_kind = header_norm.index("kind") if "kind" in header_norm else None
        idx_lvl = header_norm.index("level") if "level" in header_norm else None
        issues: list[str] = []
        inters: list[str] = []
        leaves: list[str] = []
        parent_map: dict[str, str] = {}
        for row in raw_rows[1:]:
            nid = row[idx_nid] if idx_nid < len(row) else ""
            pid = row[idx_pid] if idx_pid < len(row) else ""
            if nid.strip() == "":
                continue
            if pid.strip() != "":
                parent_map[nid] = pid
            kind = row[idx_kind].strip().lower() if idx_kind is not None and idx_kind < len(row) else ""
            lvl = row[idx_lvl].strip() if idx_lvl is not None and idx_lvl < len(row) else ""
            if kind == "issue" or lvl == "2":
                issues.append(nid)
            elif kind == "intermediate" or lvl == "1":
                inters.append(nid)
            elif kind in {"base", "leaf"} or lvl == "0":
                leaves.append(nid)
        inter_to_issue = {n: parent_map[n] for n in inters if n in parent_map}
        issue_to_inters: dict[str, list[str]] = {iss: [] for iss in issues}
        for n, p in inter_to_issue.items():
            issue_to_inters.setdefault(p, []).append(n)
        leaf_to_inter = {n: parent_map[n] for n in leaves if n in parent_map}
        return AngelicSchema(
            issues=issues,
            intermediates=inters,
            leaves=leaves,
            inter_to_issue=inter_to_issue,
            issue_to_inters=issue_to_inters,
            leaf_to_inter=leaf_to_inter,
        )

    # Case A2: Factor / Type / Parent ANGELIC schema (as in real ECHR_Article6_ADM_Ascribe)
    if "factor" in header_norm and "type" in header_norm and "parent" in header_norm:
        idx_fac = header_norm.index("factor")
        idx_typ = header_norm.index("type")
        idx_par = header_norm.index("parent")
        nodes_order: list[str] = []
        node_types: dict[str, str] = {}
        parent_map = {}
        unique_keys((row[idx_fac], None) for row in raw_rows[1:] if len(row) > idx_fac)
        for row in raw_rows[1:]:
            fac = row[idx_fac] if idx_fac < len(row) else ""
            typ = row[idx_typ].strip().lower() if idx_typ < len(row) else ""
            par = row[idx_par] if idx_par < len(row) else ""
            if fac.strip() == "":
                continue
            if fac not in node_types:
                nodes_order.append(fac)
            node_types[fac] = typ
            if par.strip() != "" and par.strip().upper() != "NONE":
                parent_map[fac] = par

        def _depth(n: str) -> int:
            d = 0
            cur = n
            seen: set[str] = set()
            while cur in parent_map and cur not in seen:
                seen.add(cur)
                cur = parent_map[cur]
                d += 1
            return d

        issues = []
        inters = []
        leaves = []
        for n in nodes_order:
            t = node_types[n]
            if "out" in t or "root" in t or n not in parent_map:
                continue
            if "issue" in t:
                issues.append(n)
            elif "inter" in t:
                inters.append(n)
            elif "leaf" in t or "base" in t:
                leaves.append(n)
            else:
                d = _depth(n)
                if d == 1:
                    issues.append(n)
                elif d == 2:
                    inters.append(n)
                elif d >= 3:
                    leaves.append(n)

        # Deduplicate preserving order
        issues = list(dict.fromkeys(issues))
        inters = list(dict.fromkeys(inters))
        leaves = list(dict.fromkeys(leaves))
        inter_to_issue = {n: parent_map[n] for n in inters if n in parent_map}
        issue_to_inters = {iss: [] for iss in issues}
        for n, p in inter_to_issue.items():
            issue_to_inters.setdefault(p, []).append(n)
        leaf_to_inter = {n: parent_map[n] for n in leaves if n in parent_map}
        return AngelicSchema(
            issues=issues,
            intermediates=inters,
            leaves=leaves,
            inter_to_issue=inter_to_issue,
            issue_to_inters=issue_to_inters,
            leaf_to_inter=leaf_to_inter,
        )

    # Case B: tabular ANGELIC hierarchy CSV (columns for Root/Issue/Intermediate/Leaf)
    ncols = max(len(r) for r in raw_rows)
    # Detect whether row 0 is a header row (none of row 0's cells appear in jsonl_factor_keys)
    has_header = not any(cell in jsonl_factor_keys for cell in header)
    data_rows = raw_rows[1:] if has_header else raw_rows

    # Carry forward merged empty cells in left columns whenever a right column is populated
    last_seen = [""] * ncols
    filled_rows: list[list[str]] = []
    for row in data_rows:
        padded = list(row) + [""] * (ncols - len(row))
        non_empty_indices = [j for j, c in enumerate(padded) if c.strip() != ""]
        if not non_empty_indices:
            continue
        max_j = max(non_empty_indices)
        cur = list(padded)
        for j in range(ncols):
            if cur[j].strip() != "":
                last_seen[j] = cur[j]
            elif j < max_j and last_seen[j].strip() != "":
                cur[j] = last_seen[j]
        filled_rows.append(cur)

    # Identify issue, intermediate, and leaf columns
    col_uniques: list[list[str]] = []
    for j in range(ncols):
        seen: list[str] = []
        seen_set: set[str] = set()
        for r in filled_rows:
            val = r[j]
            if val.strip() != "" and val not in seen_set:
                seen_set.add(val)
                seen.append(val)
        col_uniques.append(seen)

    issue_col: int | None = None
    inter_col: int | None = None
    leaf_col: int | None = None

    for j, uniq in enumerate(col_uniques):
        uset = set(uniq)
        if uset and uset <= jsonl_factor_keys:
            if len(uniq) == 18:
                inter_col = j
            elif len(uniq) == 5:
                issue_col = j

    if inter_col is None or issue_col is None:
        # Fallback by header keywords or cardinality ordering
        for j, uniq in enumerate(col_uniques):
            h = header_norm[j] if has_header and j < len(header_norm) else ""
            if inter_col is None and ("inter" in h or len(uniq) == 18):
                inter_col = j
            elif issue_col is None and ("issue" in h or len(uniq) == 5):
                issue_col = j

    if inter_col is None or issue_col is None:
        raise ValueError(
            f"Could not identify Issue(5) and Intermediate(18) columns in art6_angelic_design.csv; "
            f"header={header!r}, column unique counts={[len(u) for u in col_uniques]}, "
            f"sample_row={filled_rows[0] if filled_rows else []!r}, "
            f"sample_jsonl_keys={sorted(jsonl_factor_keys)[:8]!r}"
        )

    for j, uniq in enumerate(col_uniques):
        if j in (issue_col, inter_col):
            continue
        if len(uniq) == 34:
            leaf_col = j
            break
    if leaf_col is None:
        for j in range(inter_col + 1, ncols):
            if col_uniques[j]:
                leaf_col = j
                break
    if leaf_col is None:
        raise ValueError("Could not identify Leaf column in art6_angelic_design.csv")

    issues = col_uniques[issue_col]
    intermediates = col_uniques[inter_col]
    leaves = col_uniques[leaf_col]
    inter_to_issue: dict[str, str] = {}
    issue_to_inters: dict[str, list[str]] = {iss: [] for iss in issues}
    leaf_to_inter: dict[str, str] = {}

    for r in filled_rows:
        iss = r[issue_col]
        inter = r[inter_col]
        leaf = r[leaf_col]
        if iss.strip() != "" and inter.strip() != "":
            if inter in inter_to_issue and inter_to_issue[inter] != iss:
                raise ValueError(f"Intermediate {inter!r} mapped to multiple issues")
            inter_to_issue[inter] = iss
            if inter not in issue_to_inters.setdefault(iss, []):
                issue_to_inters[iss].append(inter)
        if inter.strip() != "" and leaf.strip() != "":
            leaf_to_inter[leaf] = inter

    return AngelicSchema(
        issues=issues,
        intermediates=intermediates,
        leaves=leaves,
        inter_to_issue=inter_to_issue,
        issue_to_inters=issue_to_inters,
        leaf_to_inter=leaf_to_inter,
    )


def classify_vote(pos: int, neg: int, none: int, tau_pct: int) -> int | None:
    """
    Exact integer majority vote rule (`tau_pct in (50, 75, 100)`):
    - `total == 0 -> None` (missing / unannotated)
    - `pos == neg -> 0` (tie between pos and neg collapses to none, never forced)
    - `100 * max(pos, neg) < tau_pct * total -> 0`
    - `else 1 if pos > neg else -1` (allows 50% ties with `none`, never `pos == neg`)
    """
    total = pos + neg + none
    if total == 0:
        return None
    if pos == neg:
        return 0
    if 100 * max(pos, neg) < tau_pct * total:
        return 0
    return 1 if pos > neg else -1


def load_real_echr_corpus(
    repo_dir: Path,
    commit: str = PINNED_COMMIT,
    enforce_real_provenance: bool = True,
    allow_dir_fallback: bool = False,
) -> tuple[AngelicSchema, list[CaseRecord], dict[str, Any]]:
    if enforce_real_provenance and (commit != PINNED_COMMIT or allow_dir_fallback):
        raise ValueError("Real provenance requires the pinned Git commit and no directory fallback")
    license_bytes = read_pinned_blob(repo_dir, commit, "LICENSE", allow_dir_fallback=allow_dir_fallback)
    lic_meta = verify_license(license_bytes)

    non_bytes = read_pinned_blob(
        repo_dir, commit, "datasets/Overall_non_stats.json", allow_dir_fallback=allow_dir_fallback
    )
    vio_bytes = read_pinned_blob(
        repo_dir, commit, "datasets/Overall_vio_stats.json", allow_dir_fallback=allow_dir_fallback
    )
    csv_bytes = read_pinned_blob(
        repo_dir, commit, "art6_angelic_design.csv", allow_dir_fallback=allow_dir_fallback
    )

    non_rows = parse_jsonl_records(non_bytes)
    vio_rows = parse_jsonl_records(vio_bytes)

    non_ids = [cid for cid, _ in non_rows]
    vio_ids = [cid for cid, _ in vio_rows]
    if len(non_ids) != len(set(non_ids)) or len(vio_ids) != len(set(vio_ids)):
        raise ValueError("Duplicate case IDs within Overall_non_stats or Overall_vio_stats.")
    overlap = set(non_ids) & set(vio_ids)
    if overlap:
        raise ValueError(f"Case IDs appear in both non-violation and violation files: {sorted(overlap)[:5]}")

    jsonl_keys: set[str] = set()
    for _, vmap in non_rows + vio_rows:
        jsonl_keys.update(vmap.keys())

    schema = parse_angelic_csv(csv_bytes, jsonl_keys)

    if enforce_real_provenance:
        if len(schema.issues) != 5 or len(schema.intermediates) != 18 or len(schema.leaves) != 34:
            raise ValueError(
                f"Expected 5 issues / 18 intermediates / 34 leaves, got "
                f"{len(schema.issues)}/{len(schema.intermediates)}/{len(schema.leaves)}"
            )
        required = set(schema.intermediates + schema.issues)
        unique_keys((k, None) for k in schema.intermediates + schema.issues + schema.leaves)
        for cid, votes in non_rows + vio_rows:
            if not required <= votes.keys() or len({sum(votes[k]) for k in required}) != 1:
                raise ValueError(f"{cid}: incomplete or inconsistent pinned vote schema")
        missing_inter = [k for k in schema.intermediates if k not in jsonl_keys]
        if missing_inter:
            raise ValueError(f"Intermediate factors missing from JSONL keys: {missing_inter}")
        if "Access to Court " not in (set(schema.issues) | set(schema.intermediates)):
            raise ValueError("Expected trailing-space key 'Access to Court ' missing from CSV schema.")
        if "Access to Court " not in jsonl_keys:
            raise ValueError("Expected trailing-space key 'Access to Court ' missing from JSONL keys.")

    cases: list[CaseRecord] = []
    for outcome, raw_list in (("plaintiff", non_rows), ("defendant", vio_rows)):
        for cid, vmap in raw_list:
            inter_totals = [
                sum(vmap.get(inter, (0, 0, 0)))
                for inter in schema.intermediates
            ]
            annotated = any(t > 0 for t in inter_totals)
            nonzero_totals = [t for t in inter_totals if t > 0]
            n_votes_max = max(nonzero_totals) if nonzero_totals else 0
            n_votes_min = min(nonzero_totals) if nonzero_totals else 0
            uniform = len(set(nonzero_totals)) <= 1
            cases.append(
                CaseRecord(
                    case_id=cid,
                    outcome=outcome,
                    votes=vmap,
                    annotated_inter=annotated,
                    n_votes=n_votes_max,
                    n_votes_min=n_votes_min,
                    n_votes_uniform=uniform,
                )
            )

    p_total = sum(1 for c in cases if c.outcome == "plaintiff")
    d_total = sum(1 for c in cases if c.outcome == "defendant")
    p_ann = sum(1 for c in cases if c.outcome == "plaintiff" and c.annotated_inter)
    d_ann = sum(1 for c in cases if c.outcome == "defendant" and c.annotated_inter)
    p_miss = p_total - p_ann
    d_miss = d_total - d_ann

    if enforce_real_provenance:
        if (len(cases), p_total, d_total) != (735, 205, 530):
            raise ValueError(f"Expected 735 (205 P / 530 D), got {(len(cases), p_total, d_total)}")
        if (p_ann + d_ann, p_ann, d_ann) != (695, 204, 491):
            raise ValueError(f"Expected 695 annotated (204 P / 491 D), got {(p_ann + d_ann, p_ann, d_ann)}")
        if (p_miss + d_miss, p_miss, d_miss) != (40, 1, 39):
            raise ValueError(f"Expected 40 missing (1 P / 39 D), got {(p_miss + d_miss, p_miss, d_miss)}")

    provenance = {
        "repo_commit": commit,
        **lic_meta,
        "trailing_space_key_preserved": "Access to Court " in jsonl_keys,
        "total_cases": len(cases),
        "non_violation_cases": p_total,
        "violation_cases": d_total,
        "annotated_cases": p_ann + d_ann,
        "annotated_non_violation": p_ann,
        "annotated_violation": d_ann,
        "missing_all_zero_cases": p_miss + d_miss,
        "missing_non_violation": p_miss,
        "missing_violation": d_miss,
        "csv_issues": len(schema.issues),
        "csv_intermediates": len(schema.intermediates),
        "csv_leaves": len(schema.leaves),
    }
    return schema, cases, provenance


def encode_cases_at_tau(
    schema: AngelicSchema, cases: list[CaseRecord], tau_pct: int
) -> list[dict[str, Any]]:
    encoded: list[dict[str, Any]] = []
    for c in cases:
        p_mask = 0
        d_mask = 0
        labels: list[int | None] = []
        for idx, inter in enumerate(schema.intermediates):
            pos, neg, none = c.votes.get(inter, (0, 0, 0))
            lbl = classify_vote(pos, neg, none, tau_pct)
            labels.append(lbl)
            if lbl == 1:
                p_mask |= 1 << idx
            elif lbl == -1:
                d_mask |= 1 << idx
        w_mask = p_mask if c.outcome == "plaintiff" else d_mask
        l_mask = d_mask if c.outcome == "plaintiff" else p_mask
        issue_vec = tuple(
            classify_vote(*c.votes.get(iss, (0, 0, 0)), tau_pct=tau_pct)
            for iss in schema.issues
        )
        encoded.append(
            {
                "case_id": c.case_id,
                "outcome": c.outcome,
                "p_mask": p_mask,
                "d_mask": d_mask,
                "w_mask": w_mask,
                "l_mask": l_mask,
                "active": w_mask != 0,
                "annotated_inter": c.annotated_inter,
                "n_votes": c.n_votes,
                "labels": labels,
                "issue_vec": issue_vec,
            }
        )
    return encoded
