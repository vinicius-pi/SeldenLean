"""Independent set-based decision tree evaluator on the frozen cross-check slice."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
import sys

facts = [frozenset(i for i in range(4) if m >> i & 1)
         for m in range(16) if m & 3 and m & 12]
cases = [(f,i) for f in facts for i in sorted(f)]


def clashes(a,b):
    return a[1]//2 != b[1]//2 and a[1] in b[0] and b[1] in a[0]


def histories(side):
    rows = [h for h in permutations(cases, 2) if not clashes(*h)]
    out = Counter()
    for x,y in product(rows, repeat=2):
        choices = [(True,False) if a[1]//2 != side and b[1]//2 != side else (True,)
                   for a,b in zip(x,y)]
        for keep in product(*choices):
            out[tuple(frozenset(c for c,k in zip(w,keep) if k) for w in (x,y))] += 1
    return out


def run(side):
    target = facts[0]
    opponent = {x for x in target if x//2 != side}
    def supports(c):
        return c[1]//2 == side and c[1] in target and opponent <= c[0]

    @lru_cache(None)
    def initial(d):
        return (any(map(supports,d)),frozenset(t for t in cases if
                                             all(not clashes(t,c) for c in d)))
    games = Counter()
    for worlds,count in histories(side).items():
        games[tuple(map(initial,worlds))] += count
    for k in range(4):
        choices = [p for p in range(512) if p.bit_count() == k]
        for p in sorted({choices[0],choices[len(choices)//2],choices[-1]}):
            pool = [f for j,f in enumerate(facts) if p >> j & 1]
            @lru_cache(None)
            def project(w):
                g,menu = w
                replies = frozenset(r for r in menu if r[0] in pool)
                code = (int(g)<<24) + sum(1<<cases.index(r) for r in replies)
                return code,(g,replies)
            weights = Counter()
            states = {}
            for pair,count in games.items():
                codes,worlds = zip(*(project(w) for w in pair))
                weights[codes] += count
                states[codes] = frozenset(worlds)

            @lru_cache(None)
            def rec(h,worlds):
                if not worlds:
                    raise ValueError("empty belief")
                if all(g for g,_ in worlds):
                    return True,frozenset()
                if not h:
                    return False,frozenset()
                branches = {}
                for f in pool:
                    menus = [set(t for t in menu if t[0] == f) for _,menu in worlds]
                    if not all(menus):
                        continue
                    for t in set.union(*menus):
                        successor = frozenset((g or supports(t),frozenset(
                            r for r in menu if not clashes(t,r)))
                            for g,menu in worlds if t in menu)
                        branches[t] = rec(h-1,successor)
                bad = {r[0] for r,child in branches.items() if not child[0]}
                win = any(r[0] not in bad for r in branches)
                edges = frozenset((r,child) for r,child in branches.items()
                                  if (r[0] not in bad if win else not child[0]))
                return win,edges

            for h in range(4):
                labels = {}
                for x,y in sorted(weights):
                    obj = rec(h,states[x,y])
                    label = labels.setdefault(obj, 2*len(labels)+int(not obj[0]))
                    yield f"row {side} 5 {p} {h} {x} {y} {weights[x,y]} {label}"


if __name__ == '__main__':
    with open(sys.argv[1]) as file:
        n=0
        for side in (0,1):
            for actual in run(side):
                expected=file.readline().strip()
                if actual != expected:
                    raise ValueError((actual,expected))
                n+=1
        if not n or file.readline():
            raise ValueError("row count")
    print(n,"profile rows, weights, outcomes and partition labels match")
