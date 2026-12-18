from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json
from . import spectrum as base


ROOT = Path(__file__).resolve().parents[1]
INPUT_SHA256_CONVENTION = ("Exact bytes for Python sources, JSON inputs and upstream Git blobs, "
                           "as in spectrum.json. The repository checks text out with LF.")


def input_files():
    """Every local file that shapes either report: the replay package, its driver, the inputs."""
    return sorted({*(ROOT / "replay").glob("*.py"), ROOT / "reproduce.py",
                   base.CENSUS, base.HUDOC, base.s3.CORE_PATH})


def input_sha256(paths):
    return {p.resolve().relative_to(ROOT).as_posix(): base.digest(p.read_bytes()) for p in paths}


def threshold_summary(cases):
    run = base.docket(cases)
    signatures = defaultdict(Counter)
    sides = Counter()
    for c in cases:
        signatures[c["p_mask"], c["d_mask"]][c["outcome"]] += 1
        sides[bool(c["p_mask"]) + bool(c["d_mask"])] += 1
    return dict(annotated=len(cases), winning_ratio=run["representable"],
                empty=sides[0], one_sided=sides[1], two_sided=sides[2],
                conflicts=len(run["conflict_pairs"]), spectrum=run["spectrum"],
                minority_errors=sum(min(g["plaintiff"], g["defendant"]) for g in signatures.values()))


def frontier(filing, histories, side):
    """Every key is aligned. A missed key costs one, even when missed in several worlds."""
    own, opp = ("p_mask", "d_mask") if side == "plaintiff" else ("d_mask", "p_mask")
    available = filing[own]
    gaps = [(tuple(available & ~c[own] for c in bundle
                   if c["outcome"] != side and not (c["w_mask"] & ~filing[opp])),
             all(c["outcome"] != side for c in bundle)) for bundle in zip(*histories, strict=True)]
    best = [None, None]
    repair_at_one = None
    cited = available
    while cited:
        missed = [eligible for rows, eligible in gaps if any(not (row & cited) for row in rows)]
        if all(missed):
            count, width = len(missed), cited.bit_count()
            for budget in (0, 1):
                if count <= budget and (best[budget] is None or width < best[budget]):
                    best[budget] = width
            if width == 1 and (repair_at_one is None or count < repair_at_one):
                repair_at_one = count
        cited = (cited - 1) & available
    return (*best, repair_at_one)


def bucket(results, ans):
    results[",".join("inf" if v is None else str(v) for v in ans)] += 1


def threshold_readings(views):
    # IDs, dates and public filings are held fixed. Only the historical interpretation varies.
    tables = [{q["case_id"]: q for q in views[t]} for t in (Fraction(1,2), Fraction(3,4), Fraction(1))]
    fixed = views[Fraction(3,4)]
    hist = [[], [], []]
    counted = {s: Counter() for s in ("plaintiff", "defendant")}
    inconsistent = [False]*3
    excluded = Counter()
    import itertools
    for _, group in itertools.groupby(fixed, key=lambda c: c["date"]):
        today = list(group)
        for f in today:
            if any(inconsistent):
                excluded["queries_on_inconsistent_common_support"] += 1
            else:
                for side, counts in counted.items():
                    bucket(counts, frontier(f, hist, side))
        for f in today:
            bundle = [world[f["case_id"]] for world in tables]
            n = sum(bool(c["w_mask"]) for c in bundle)
            excluded[f"historical_ids_with_{n}_valid_ratios"] += 1
            if n == 3:
                for i, c in enumerate(bundle):
                    inconsistent[i] |= any(base.conflict(c, prev) for prev in hist[i])
                    hist[i].append(c)
    return dict(queries=len(fixed),counts=excluded,frontiers=counted,
                filing_threshold="3/4",readings=["1/2","3/4","1"],
                history="Strictly earlier dates. Include an aligned ID iff every reading has a legal nonempty winning ratio. All other IDs counted by coverage. This common-support projection is required by the total-record interface.")


def s3_readings(slice_):
    worlds = [slice_[k] for k in ("left","right")]
    n = len(slice_["vertices"])
    counts, statuses = defaultdict(Counter), Counter()
    for a,b in combinations(range(n),2):
        def facts(cols,i):
            p = sum(1<<j for j in (a,b) if any(col[j]<col[i] for col in cols))
            d = sum(1<<j for j in (a,b) if any(col[i]<col[j] for col in cols))
            return dict(p_mask=p,d_mask=d,w_mask=p,outcome="plaintiff")
        for src in range(n):
            histories = [[facts(w,src)] for w in worlds]
            for dst in range(n):
                if src == dst:
                    continue
                queries = [facts(w,dst) for w in worlds]
                if not all(H[0]["w_mask"] for H in histories):
                    statuses["unrepresentable_historical_reading"] += 1
                elif queries[0] != queries[1]:
                    statuses["different_public_filing"] += 1
                else:
                    statuses["common_public_filing"] += 1
                    for side in ("plaintiff","defendant"):
                        bucket(counts[side], frontier(queries[0], histories, side))
    return dict(status=statuses,frontiers=counts,
                convention="All two-anchor subsets on the certified compact slice, all distinct source/query pairs. Historical plaintiff with maximal ratio. Equal signed filings only. One aligned ID. These overlapping counterfactual comparisons do not estimate judicial frequencies.")


def audit(repo, reference):
    schema, raw, prov = base.load_real_echr_corpus(repo)
    blobs = {p:base.digest(base.read_pinned_blob(repo,base.PINNED_COMMIT,p))
             for p in reference["corpus_blob_sha256"]}
    manifest = base.digest(json.dumps(blobs,sort_keys=True,separators=(",",":")).encode())
    if manifest != "30cbb07e425e139c4d0eac3a4d0ac18fca3ae2fe087c9d3c7f91f200a3ca01e0":
        raise ValueError("unexpected corpus manifest")
    meta, missing = base.parse_metadata(json.loads(base.HUDOC.read_bytes()),[c.case_id for c in raw],prov)
    if missing:
        raise ValueError("missing date")
    thresholds = {Fraction(v,sum(votes)) for c in raw for votes in c.votes.values()
                  if sum(votes) for v in votes} | {Fraction(1,2),Fraction(3,5),Fraction(3,4),Fraction(1)}
    table, views, cache = {}, {}, {}
    for t in sorted(thresholds):
        cases = sorted((dict(q,date=meta[q["case_id"]][0].isoformat(),formation=None,family=None)
                       for q in base.encode_cases_at_tau(schema,raw,t*100) if q["annotated_inter"]),
                       key=lambda q:(q["date"],q["case_id"]))
        if len(cases) != 695:
            raise ValueError("unexpected coverage")
        key = tuple((q["p_mask"],q["d_mask"]) for q in cases)
        if key not in cache:
            cache[key] = threshold_summary(cases)
        table[str(t)] = cache[key]
        views[t] = cases
    census, _ = base.load_census()
    # spectrum.audit already ran census_audit on this census; tests check the slices are equal.
    slices = reference["lean_slices"]
    eligible = {r["mask"] for r in census["rows"] if r["mask_kind"]=="pair"}
    triples = {r["mask"] for r in census["rows"] if r["mask_kind"]=="triple"}
    pairs = {(1<<a)|(1<<b) for a,b in combinations(range(len(schema.intermediates)),2)}
    if (len(pairs),len(eligible),len(pairs-eligible),len(triples))!=(153,118,35,5):
        raise ValueError("unexpected mask census")
    return dict(commit=base.PINNED_COMMIT,manifest_sha256=manifest,blobs=blobs,
        input_sha256_convention=INPUT_SHA256_CONVENTION,input_sha256=input_sha256(input_files()),
        thresholds=table,threshold_rule="All observed vote fractions, including none votes and zero. Use the pinned positive/negative tie and majority rule at the exact rational cutoff.",
        width_convention=reference["projection"][4:6],
        minority_unit="Count of errors on 695 labeled rows under the best deterministic classifier of signed P/D masks alone.",
        pairs=dict(eligible=sorted(eligible),excluded=sorted(pairs-eligible),
                   predicate="At 75 percent a directed walk of three arcs exists in the retrospective raw blocker graph."),
        triples=dict(selected=sorted(triples),universe=816,predicate="Membership in frozen raw two-slot obstruction cores."),
        frontier_key="Full minimum width, minimum width with one eligible aligned deletion, minimum eligible deletions at width one. inf means infeasible.",
        threshold_readings=threshold_readings(views),s3_readings={k:s3_readings(v) for k,v in slices.items()})
