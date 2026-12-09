"""Zero-training projection benchmark. Use build, score, and lean-check subcommands."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
from random import Random
import subprocess


def projection(records, query, hidden):
    return ([[p & ~hidden, d & ~hidden, r & ~hidden, s] for p, d, r, s in records if r & ~hidden],
            [v & ~hidden for v in query])


def supports(c, query, side):
    p, d, r, s = c
    own, opposite, allowed = (query[0], query[1], d) if s == 0 else (query[1], query[0], p)
    return s == side and r & own == r and opposite & allowed == opposite


def conflict(c, other):
    return c[3] != other[3] and c[2] & other[c[3]] == c[2] and other[2] & c[other[3]] == other[2]


def value(records, query, mode, side):
    return any(supports(c, query, side) and
               (mode == "flat" or not any(conflict(c, d) for d in records)) for c in records)


def build(seed=1729, per_class=12):
    if per_class < 1:
        raise ValueError("per_class must be positive")
    rng = Random(seed)
    panels, items = [], {}

    def panel(records, query, side, h, k, mode, control):
        ids, truth = [], []
        for mask in (h, k, h & k):
            base, x = projection(records, query, mask)
            key = hashlib.sha256(f"{seed}/{len(panels)}/{len(ids)}".encode()).hexdigest()[:24]
            ids.append(key)
            truth.append(value(base, x, mode, side))
            items[key] = dict(case_base=base, query=x, side=side, semantics=mode)
        panels.append(dict(ids=ids, truth=truth, semantics=mode, control=control,
                           source_base=records, source_query=query, side=side, masks=[h,k,h & k]))

    counts = Counter()
    for _ in range(5000 * per_class):
        records = []
        for _ in range(rng.randrange(1, 6)):
            s = rng.randrange(2)
            r = 1 << rng.randrange(4)
            f = [rng.randrange(16), rng.randrange(16)]
            f[s] |= r
            records.append([*f, r, s])
        x = [rng.randrange(16), rng.randrange(16)]
        s, h, k = rng.randrange(2), rng.randrange(16), rng.randrange(16)
        y = value(*projection(records, x, h & k), "flat", s)
        if counts[y] >= per_class:
            continue
        counts[y] += 1
        panel(records, x, s, h, k, "flat", "original")
        # A bijection of IDs and reversal of case order leave every answer invariant.
        def rename(a):
            return ((a << 1) & 15) | (a >> 3)
        panel([[rename(p), rename(d), rename(r), o] for p,d,r,o in reversed(records)],
              list(map(rename, x)), s, rename(h), rename(k), "flat", "renamed")
        panel(records, x, s, h, h, "flat", "duplicate")
        if min(counts[False], counts[True]) == per_class:
            break
    else:
        raise ValueError("could not balance the intersection labels")
    p = [1, 8, 1, 0]
    for opponents, h, k in [([[1,10,10,1]], 1, 2), ([[1,10,10,1],[1,12,12,1]], 2, 4)]:
        panel([p,*opponents], [1,8], 0, h, k, "para", "undercut")
    return dict(sorted(items.items())), panels


def score(items, panels, predictions):
    if set(items) != set(predictions) or any(type(v) is not bool for v in predictions.values()):
        raise ValueError("need one boolean prediction per item")
    report = {}
    for mode in ("flat", "para"):
        triples = [(p,[predictions[i] for i in p["ids"]]) for p in panels if p["semantics"] == mode
                   and p["control"] in {"original","undercut"}]
        cells = {f"{i:03b}": 0 for i in range(8)}
        labels, hits = Counter(), Counter()
        exact = 0
        for panel, pred in triples:
            cells["".join(str(int(v)) for v in pred)] += 1
            exact += pred == panel["truth"]
            for y, estimate in zip(panel["truth"], pred):
                labels[y] += 1
                hits[y] += y == estimate
        positive = sum(v for k,v in cells.items() if k.endswith("1"))
        per_mask = {}
        for index, name in enumerate(("H1","H2","intersection")):
            truth = Counter(panel["truth"][index] for panel,_ in triples)
            correct = Counter(panel["truth"][index] for panel,est in triples
                              if panel["truth"][index] == est[index])
            per_mask[name] = (sum(correct[y]/truth[y] for y in (False,True))/2
                              if truth[False] and truth[True] else None)
        report[mode] = dict(n=len(triples), prediction_cells=cells, per_mask_balanced_accuracy=per_mask,
                            balanced_accuracy=sum(hits[y]/labels[y] for y in (False,True))/2
                            if labels[False] and labels[True] else None,
                            exact_triple_accuracy=exact/len(triples), pattern_001=cells["001"]/len(triples),
                            pattern_001_given_positive=cells["001"]/positive if positive else None)
    def pred(p): return [predictions[i] for i in p["ids"]]
    orig = [p for p in panels if p["control"] == "original"]
    renamed = [p for p in panels if p["control"] == "renamed"]
    duplicate = [p for p in panels if p["control"] == "duplicate"]
    report["controls"] = dict(renaming_order_agreement=sum(pred(a)==pred(b) for a,b in zip(orig,renamed))/len(orig),
                              duplicate_agreement=sum(len(set(pred(p)))==1 for p in duplicate)/len(duplicate))
    return report


def lean_check(items, panels):
    """Independently project original records and queries using the Lean implementation."""
    sides = [".plaintiff", ".defendant"]
    code = ["import PrecedentLean.Projection", "open PrecedentLean PrecedentLean.FastBitBase PrecedentLean.Projection",
            "def oracle (base : List BitCase) (q : BitScenario) (s : Side) (hidden : UInt64) (para : Bool) : Bool :=",
            "  let g := (base.map (bitProjectCase (~~~hidden))).filter (fun c => c.ratioMask != 0)",
            "  let x := bitProjectScenario (~~~hidden) q",
            "  fastRequired (if para then g.filter (fun c => !(g.any (bitPairwiseConflict c))) else g) x s"]
    order = []
    for panel in panels:
        cases = ",".join(f"⟨{p},{d},{r},{sides[o]}⟩" for p,d,r,o in panel["source_base"])
        p,d = panel["source_query"]
        for mask, ident in zip(panel["masks"],panel["ids"]):
            order.append(ident)
            code.append(f'#eval oracle [{cases}] ⟨{p},{d}⟩ {sides[panel["side"]]} {mask} '
                        + ("true" if panel["semantics"] == "para" else "false"))
    result = subprocess.run(["lake","env","lean","--stdin"], input="\n".join(code)+"\n",
                            text=True,encoding="utf-8",capture_output=True,check=True)
    values = [s == "true" for s in result.stdout.splitlines() if s in ("true","false")]
    if len(values) != len(items):
        raise ValueError("incomplete Lean output")
    verified = dict(zip(order,values))
    if any([verified[i] for i in p["ids"]] != p["truth"] for p in panels):
        raise ValueError("Python and Lean disagree")
    return len(verified)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("action",choices=("build","score","lean-check"))
    cli.add_argument("--directory",type=Path,required=True)
    cli.add_argument("--predictions",type=Path)
    args=cli.parse_args()
    items, panels = build()
    if args.action == "build":
        args.directory.mkdir(parents=True,exist_ok=True)
        for name, obj in (("items",items),("gold",panels)):
            (args.directory/(name+".json")).write_text(json.dumps(obj,sort_keys=True)+"\n",encoding="utf-8")
    elif args.action == "lean-check":
        print(f"Lean verified {lean_check(items,panels)} responses")
    else:
        if args.predictions is None:
            cli.error("score requires --predictions")
        frozen = json.loads((args.directory/"items.json").read_bytes())
        gold = json.loads((args.directory/"gold.json").read_bytes())
        if frozen != items or gold != panels:
            raise ValueError("benchmark differs from the deterministic release")
        print(json.dumps(score(items,panels,json.loads(args.predictions.read_bytes())),indent=2))


if __name__ == "__main__":
    main()
