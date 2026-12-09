from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, groupby, product
from pathlib import Path
import json
from . import s3
from .corpus import PINNED_COMMIT, load_real_echr_corpus, encode_cases_at_tau, read_pinned_blob
from .dates import parse_metadata, family_ids
from .census import CENSUS, load_census


ROOT = Path(__file__).resolve().parents[1]


HUDOC = ROOT / "inputs/hudoc-index.json"


def digest(data):
    return sha256(data).hexdigest()


def spectrum(rows):
    """Exact finite set packing and hitting set on distinct rows (duplicates are immaterial)."""
    distinct = sorted(set(rows), key=lambda r: (r.bit_count(), r))
    nonempty = [r for r in distinct if r]
    minimal = [r for r in nonempty if not any(t != r and t & r == t for t in nonempty)]
    # Replacing a superset by a subset preserves disjointness for nonempty edges.
    unions = {0: 0}
    for row in minimal:
        for used, count in list(unions.items()):
            if not used & row:
                unions[used | row] = max(unions.get(used | row, 0), count + 1)
    nu = max(unions.values()) + int(0 in distinct)
    if 0 in distinct:
        return [nu, None]
    universe = 0
    for r in minimal:
        universe |= r
    bits = [1 << i for i in range(universe.bit_length()) if universe >> i & 1]
    for size in range(len(bits) + 1):
        if any(all(sum(chosen) & row for row in minimal) for chosen in combinations(bits, size)):
            return [nu, size]
    raise AssertionError("nonempty edges admit their union")


def conflict(a, b):
    return (a['outcome'] != b['outcome'] and not a['w_mask'] & ~b['l_mask']
            and not b['w_mask'] & ~a['l_mask'])


def profile(query, prior, bad):
    sides = []
    for side, own, other in [('plaintiff', 'p_mask', 'd_mask'), ('defendant', 'd_mask', 'p_mask')]:
        rows = {query[own]}
        for old in prior:
            if old['outcome'] != side and not old['w_mask'] & ~query[other]:
                rows.add(query[own] & ~old[own])
        sides.append(rows)
    actual = [0] if bad else [p | d for p in sides[0] for d in sides[1]]
    return spectrum(actual), [spectrum(rows) for rows in sides]


def docket(cases):
    prior, pairs, filings, events = [], [], [], []
    for day, group in groupby(cases, key=lambda r: r['date']):
        today = list(group)
        for q in today:
            widths, side_widths = profile(q, prior, bool(pairs))
            filings.append(dict(id=q['case_id'], date=day, formation=q['formation'], family=q['family'],
                                outcome=q['outcome'], p=q['p_mask'], d=q['d_mask'],
                                admissible=bool(q['p_mask'] and q['d_mask']), can_enter=bool(q['w_mask']),
                                prior_size=len(prior), prior_conflicts=len(pairs), nu_tau=widths,
                                side_rows_PD=side_widths))
        before = len(pairs)
        for q in today:
            if q['w_mask']:
                for old in prior:
                    if conflict(q, old):
                        pairs.append([old['case_id'], q['case_id']])
                prior.append(q)
        events.append([day, len(prior), len(pairs) - before, len(pairs)])
    return dict(filings=filings, conflict_pairs=pairs, day_end=events,
                spectrum=dict(sorted(Counter(str(q['nu_tau']) for q in filings).items())),
                consistent_prefix_queries=sum(q['prior_conflicts'] == 0 for q in filings),
                representable=len(prior))


def census_audit(repo, census):
    _, provenance, ids, full, buckets, _, masks = s3.census_inputs(repo)
    rows = {r['mask']: r for r in census['rows']}
    if (len(rows) != len(census['rows']) or set(rows) != {m for m, _, _ in masks}
            or ids != census['case_ids_by_index'] or provenance != census['corpus']):
        raise ValueError("census universe mismatch")
    results, slices = [], {}
    for mask, _, k in sorted(masks):
        row = rows[mask]
        edges = s3.rel._collect_mask_edges(mask, full, buckets)
        graph_hash = s3.raw_graph_hash(edges, ids)
        cert = row['raw_certificate']
        core = sorted(set(map(tuple, cert['lower_raw_edges'])))
        left = {v: tuple(int(t)-1 for t in trits) for v, trits in cert['upper_raw_witness']}
        def valid(world):
            return all(any(x < y for x,y in zip(world[u],world[v])) for u,v in edges)
        if (graph_hash != row['raw_graph_sha256'] or set(left) != {v for e in edges for v in e}
                or len(left) != len(cert['upper_raw_witness'])
                or not all(len(x) == k and all(t in (-1,0,1) for t in x) for x in left.values())
                or not set(core) <= edges or s3.finite_sat(core, k-1) or not valid(left)):
            raise ValueError(f"invalid lower or upper certificate {mask}")
        # Try the recorded change, then exhaust one-vertex changes in deterministic order.
        static = row['static_distinguishing_witness']
        chosen = ids.index(static['case_id'])
        red = s3.rel.twin_reduce_digraph(edges)
        twins = sorted(red['classes'][red['v_to_cls'][chosen]])
        alt = tuple(static['orbit_2_vec'])
        right = left | dict.fromkeys(twins, alt)
        if not valid(right) or s3.rel._are_slot_permutations(left,right,k):
            for v, vector in product(sorted(left), product((-1,0,1),repeat=k)):
                right = left | {v: vector}
                if right != left and valid(right) and not s3.rel._are_slot_permutations(left,right,k):
                    break
            else:
                raise ValueError(f"second orbit unavailable {mask}")
        changed = sorted(v for v in left if left[v] != right[v])
        results.append(dict(mask=mask, kind=row['mask_kind'], edges=len(edges), vertices=len(left),
                            raw_graph_sha256=graph_hash, minimum=k, changed_vectors=[
                                [v, list(right[v])] for v in changed], lower_core=core))
        if mask == 131075 or mask == 65600:
            vertices = sorted({v for e in core for v in e} | {changed[0]})
            # Include additional raw vertices only if needed to witness distinct orbits.
            for v in sorted(left):
                if not s3.rel._are_slot_permutations({i:left[i] for i in vertices},
                                                     {i:right[i] for i in vertices}, k):
                    break
                if v not in vertices:
                    vertices.append(v)
            # Join the changed case to a real edge even when the lower core is disjoint.
            neighbors = sorted(v if u==changed[0] else u for u,v in edges if changed[0] in (u,v))
            if not set(neighbors) & set(vertices):
                vertices.append(neighbors[0])
            vertices.sort()
            slices[str(mask)] = dict(vertices=vertices, ids=[ids[i] for i in vertices],
                edges=sorted((vertices.index(u),vertices.index(v)) for u,v in edges
                             if u in vertices and v in vertices),
                left=list(zip(*(left[i] for i in vertices))), right=list(zip(*(right[i] for i in vertices))))
    return results, slices


def audit(repo):
    census, _ = load_census()
    schema, raw, prov = load_real_echr_corpus(repo)
    encoded = encode_cases_at_tau(schema, raw, 75)
    hudoc = json.loads(HUDOC.read_bytes())
    ids = [q['case_id'] for q in encoded]
    meta, unresolved = parse_metadata(hudoc, ids, prov)
    if unresolved or len(meta) != len(raw) or len(set(ids)) != len(raw):
        raise ValueError("unresolved or duplicate metadata")
    families = family_ids(meta)
    records = {r['itemid']: r for batch in hudoc['batches'] for r in batch['rows']}
    for q in encoded:
        cid = q['case_id']
        labels = set(records[cid]['documentcollectionid2'].split(';')) & {'CHAMBER','GRANDCHAMBER'}
        q.update(date=meta[cid][0].isoformat(), family=families[cid],
                 formation=next(iter(labels)) if len(labels)==1 else 'UNRESOLVED')
    cases = sorted((q for q in encoded if q['annotated_inter']),key=lambda q:(q['date'],q['case_id']))
    if len(cases) != prov['annotated_cases'] or len(cases) != 695:
        raise ValueError("annotation coverage mismatch")
    census_rows, slices = census_audit(repo, census)
    strata = {s:docket([q for q in cases if q['formation']==s]) for s in sorted({q['formation'] for q in cases})}
    paths = ['LICENSE','art6_angelic_design.csv','datasets/Overall_non_stats.json','datasets/Overall_vio_stats.json']
    blobs = {p:digest(read_pinned_blob(repo,PINNED_COMMIT,p)) for p in paths}
    # Opposite maximal ratios can conflict for some permitted nonempty ratio choices
    # iff each winner shares a favorable atom with the other record's losing side.
    possible = []
    counts = Counter()
    for i, a in enumerate(cases):
        for b in cases[i+1:]:
            common_a = a['w_mask'] & b['l_mask']
            common_b = b['w_mask'] & a['l_mask']
            if a['outcome'] != b['outcome'] and common_a and common_b:
                possible.append([a['case_id'], b['case_id'], (common_a & -common_a).bit_length()-1,
                                 (common_b & -common_b).bit_length()-1, b['date']])
                counts['/'.join(sorted([a['formation'],b['formation']]))] += 1
    first_day = min((p[-1] for p in possible), default=None)
    ambiguity = dict(pair_columns=['first_id','second_id','first_singleton','second_singleton','both_entered_by'],
        possible_pairs=possible, formation_counts=dict(counts), first_day=first_day,
        consistent_under_every_nonempty_winning_subratio=sum(first_day is None or q['date']<=first_day for q in cases),
        note="At 75%, any nonempty subset of the encoded winner factors is allowed. Each pair has its own singleton witness. These alternatives are sensitivity tests; the corpus supplies votes and outcomes, not an adjudicated ratio.")
    signatures = defaultdict(list)
    family_records = defaultdict(list)
    for q in encoded:
        family_records[q['family']].append(dict(id=q['case_id'], date=q['date'], formation=q['formation'],
            outcome=q['outcome'], annotated=q['annotated_inter'], signed=[q['p_mask'], q['d_mask']]))
        if q['annotated_inter']:
            signatures[q['p_mask'], q['d_mask']].append(q)
    mixed = [dict(p=p,d=d,ids=[q['case_id'] for q in group],
                  labels=dict(Counter(q['formation']+'/'+q['outcome'] for q in group)))
             for (p,d), group in sorted(signatures.items()) if len({q['outcome'] for q in group}) > 1]
    labels = dict(mixed_signed_scenarios=mixed, multi_judgment_families={
        family:sorted(rows,key=lambda r:(r['date'],r['id'])) for family,rows in family_records.items()
        if len(rows)>1}, classification="HUDOC formation joins and original outcome files by item ID. A shared application identifies a family, without proving a referral or final legal label.")
    bridge = slices['131075']
    def comparison_menu(columns):
        def facts(i):
            return {(j,side) for j in (2,3) for side,a,b in [('p',j,i),('d',i,j)]
                    if any(col[a]<col[b] for col in columns)}
        base, filed = facts(0), facts(3)
        wins = {x for x in base if x[1]=='p'}
        if not wins:
            raise ValueError('unrepresentable source at comparison interface')
        return sorted(filed), sorted((j,s) for j,s in filed
            if s=='p' or not (wins<=filed and (j,s) in base))
    left_f, left_menu = comparison_menu(bridge['left'])
    right_f, right_menu = comparison_menu(bridge['right'])
    if left_f != right_f or not set(left_menu)-set(right_menu) or not set(left_menu)&set(right_menu):
        raise ValueError("no shared admissible separating filing and common reply")
    interactive = dict(mask=131075, anchors=[2,3], source=0, query=3, cap=1, filing=left_f,
        left_menu=left_menu,right_menu=right_menu,
        interpretation="Compact vertex IDs. Strictly improving on anchor gives P; reversing gives D. Real source 0 has formal plaintiff outcome. One-case dockets with maximal winning ratio. Off-graph comparisons are counterfactual observables. A separating reply and a shared reply both exist.")
    sensitivity = {}
    for threshold in (50, 100):
        other = {r['case_id']:r for r in encode_cases_at_tau(schema,raw,threshold)}
        all_rows = [q | other[q['case_id']] for q in cases]
        sensitivity[str(threshold)] = docket(all_rows)
    return dict(formation_and_labels=labels, comparison_interface=interactive, ratio_indeterminacy=ambiguity, vote_threshold_sensitivity=sensitivity, schema=1, upstream_commit=PINNED_COMMIT, corpus=prov, corpus_blob_sha256=blobs,
        corpus_manifest_sha256=digest(json.dumps(blobs,sort_keys=True,separators=(',',':')).encode()),
        local_inputs_sha256={p.relative_to(ROOT).as_posix():digest(p.read_bytes()) for p in
        [Path(__file__).resolve(),CENSUS,HUDOC,s3.CORE_PATH]}, factor_order=schema.intermediates,
        projection=[
        "Non-violation = formal plaintiff, violation = formal defendant, following the pinned encoder.",
        "Vote threshold 75% of positive, negative and none total; ties, missing and below threshold give no signed atom. Index is the original intermediate position. No fallback.",
        "Every annotated row is a filing. Enter as precedent iff the full winning-side ratio is nonempty. Both sides nonempty marks AdmissibleFiling. Empty or one-sided queries remain enumerated.",
        "Strictly earlier judgment dates; insert the whole day after querying. No same-family suppression. Case names inert. Each day_end records date, representable docket size, new and cumulative unordered conflict pairs.",
        "nu_tau uses distinct obligation edges, counts the empty edge once for packing, null denotes no transversal. If an empty edge occurs, VerifiedSolver.checkPacking also accepts arbitrarily many repetitions of it; finite nu here is the set-family convention.",
        "nu_tau is the actual either-outcome ReplyObligations.obligations product or singleton empty row on inconsistent bases. side_rows_PD uses separate plaintiff/defendant rows, only legally interpretable on consistent prefixes.",
        "Formation labels use exact HUDOC documentcollectionid2 tokens. Within-formation dockets are descriptive restrictions. Formation and shared application numbers do not adjudicate referral, overruling, authority, or the correct latent ratio.",
        "S3 uses the original 735-index universe of the frozen census, including 40 missing records; graph hashes bind all incident edges. The chronological docket uses precisely 695 annotated records.",
        "S3 second assignments are deltas from every frozen upper witness. Both assignments replay on every edge; non-equivalence is under one global column permutation."],
        missing_indices=[i for i,q in enumerate(encoded) if not q['annotated_inter']],
        pooled=docket(cases), within_formation=strata, census=census_rows, lean_slices=slices)
