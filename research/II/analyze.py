"""Check completeness and reproduce report aggregates without rebuilding Lean."""
import csv
from collections import Counter, defaultdict
from itertools import product
from math import comb
from pathlib import Path
from statistics import median
import sys
import json

from check_bundle import require, run

S = Path(__file__).resolve().parent
sizes = (2,4,6,8)


def census(path):
    with path.open() as f:
        rows = [{k:int(v) for k,v in r.items()} for r in csv.DictReader(f)]
    keys = set(product(range(2), (5,6,7,9,10,11,13,14,15),
                       (i for i in range(512) if i.bit_count() <= 3), range(4)))
    counts = [Counter() for _ in range(4)]
    for row in rows:
        task = tuple(row[k] for k in ("side","target","pool","horizon"))
        keys.remove(task)
        require((row["raw"], row["original_unordered_pairs"],row["edited_pairs"]) ==
                (287088,44944,45521), "weight discrepancy")
        require(row["profiles"] >= row["unlabelled"] >= row["live_inputs"] >=
                row["strict_inputs"] >= row["strict_merged_inputs"], "invalid refinement")
        require(row["classes"] == row["live_classes"] + bool(row["goal_profiles"])
                + bool(row["dead_profiles"]), "constants")
        for group in ("strict_","strict_win_","live_"):
            require(row[group+"inputs"] >= row[group+"classes"], "classes")
        counts[task[3]].update(row)
        counts[task[3]]["cells_with_strict_win_merge"] += row["strict_merged_win_inputs"] > 0
    require(not keys, "missing tasks")
    fields = ("raw profiles unlabelled classes live_inputs live_classes merged_live_inputs "
              "strict_inputs strict_classes strict_merged_inputs strict_win_inputs strict_win_classes "
              "strict_merged_win_inputs cells_with_strict_win_merge").split()
    return [{k:c[k] for k in fields} for c in counts]


def chains(folder):
    rows = (folder / "chains.txt").read_text().splitlines()
    checked = (folder / "validated.csv").read_text().splitlines()
    data = [json.loads(x) for x in (folder / "repairs.jsonl").read_text().splitlines()]
    stats = []
    for k,book in zip(sizes,data,strict=True):
        n = k//2
        sigs, reduced, count = set(), set(), 0
        for j,e in enumerate(book["repairs"]):
            ids = e['delete']
            base = [[i < a if i < n else i-n >= a for i in range(k)] for a in range(n+1)]
            var = [i+12 in ids for i in range(k)]
            degrees = sorted(map(sum,zip(var,*base)))
            clean = var not in base
            sigs.add(tuple(degrees))
            if clean:
                count += 1
                reduced.add(tuple(degrees))
            rows.remove(f"edit,{k},{ids},{degrees},{n+2+int(clean)}")
            checked.remove(f"same,{k},{j},1,2")
        stats.append([k,comb(k,n),comb(k,n),1,len(sigs),count,len(reduced)])
        rows.remove("scale,"+",".join(map(str,stats[-1])))
    require(not rows and not checked, "extra evidence rows")
    return stats


def times(folder):
    data = defaultdict(list)
    with open(folder / "ablation.csv") as source:
        rows = list(csv.reader(source))
    for k in sizes:
        for m in (1, min(16,2**(k+1))):
            for i in range(5):
                for j in range(2):
                    tag,x,y,z,a,b,t = rows.pop(0)
                    require((tag,int(x),int(y),z,int(a),int(b)) ==
                            ("ablation",k,i,str(bool((i+j)%2)).lower(),comb(k,k//2),m), "ablation order")
                    data[f"extra-{k}-{m}-{z}"].append(int(t)/1e6)
    require(not rows,"ablation length")
    with open(folder / "benchmark.csv") as source:
        rows = list(csv.reader(source))
    for k in sizes:
        for i in range(5):
            for j in range(4):
                mode=(i+j)%4
                for phase in ("cold","warm","invalidate"):
                    tag,x,y,z,q,a,b,t = rows.pop(0)
                    count=comb(k,k//2)
                    misses = count if mode==0 else 0 if phase=="warm" else 1 if mode==3 else count
                    require((tag,int(x),int(y),int(z),q,int(a),int(b)) ==
                            ("time",k,i,mode,phase,count,misses), "benchmark shape")
                    data[f"batch-{k}-{phase}-{mode}"].append(int(t)/1e6)
    require(not rows, "benchmark length")
    require(all(len(v)==5 and min(v)>0 for v in data.values()), "timing")
    return {k:round(median(v),6) for k,v in data.items()}


def analyze(folder):
    run(folder / "repairs.jsonl")
    results = {"by_horizon":census(folder / "census.csv"),"chains":chains(folder),
               "median_ms":times(folder)}
    for i in sizes:
        med = results["median_ms"]
        for phase in ("cold","warm","invalidate"):
            print(i,phase,*[med[f"batch-{i}-{phase}-{m}"] for m in range(4)])
    for label, marker in [("oracle.txt","23544 profile rows"),
                          ("lean-slice.txt","23544 Lean representative pairs")]:
        require(marker in (folder/label).read_text(),"missing slice")
    return results


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv)>1 else S / "evidence"
    result = analyze(root)
    if len(sys.argv)>2:
        Path(sys.argv[2]).write_text(json.dumps(result, indent=2)+"\n")
    elif (root / "summary.json").exists():
        require(result == json.loads((root / "summary.json").read_text()), "changed summary")
