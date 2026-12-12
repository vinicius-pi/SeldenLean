"""Independent width-one replay and tampering checks for the exported chains."""
from functools import lru_cache
from itertools import combinations, product
import json
import sys


def require(value, detail):
    if not value:
        raise ValueError(detail)


def tup(x):
    return tuple(map(tup, x)) if isinstance(x, list) else x


def pin(x, *tail):
    return "", (x, *tail), (x,), x[1]


def generator(n, w):
    base = []
    for i in range(3):
        z = 10 + 2*i
        favorable = i == (1 if w == 0 else 0) or (i == 2 and w != 0)
        for side, b in product(range(2), repeat=2):
            facts = [(z + (b if side == 0 else 1-b), 1-side)]
            if side == int(not favorable):
                facts.append((int(i == 2), 1-side))
            base.append(pin((z+b, side), *facts))
    more = [(100+i, 0) for i in range(2*n)]
    if w >= 2:
        j = w-2
        old = base[2]
        base[2] = old[0], old[1] + tuple(more[j:n+j]), old[2], old[3]
    return tuple(base + [pin((10 if w == 1 else 14, 1), x) for x in more])


def conflict(a, b):
    return a[3] != b[3] and set(a[2]) <= set(b[1]) and set(b[2]) <= set(a[1])


def game(row):
    n = row["factors"]//2
    q, actions, books = map(tup, (row['target'], row['pool'], row['books']))
    keys = row['keys']
    require(keys == list(range(12+2*n)) and row["worlds"] == list(range(n+3)), "identity")
    require(row["side"] == 0 and row["width"] == 1, "contract")
    more = tuple((100+i, 0) for i in range(2*n))
    require(q == ((0,0),(0,1)) + more, "target")
    for i, (name, facts) in enumerate(actions):
        k = [2,0,1][i]
        j = int(k == 2)
        extra = more if i else ()
        trial = ((j,0), (j,1)) + tuple(product(range(10+2*k,12+2*k), range(2)))
        require(name == "" and sorted(facts) == sorted(trial+extra), "filing")
    require(len(actions) == 3 and len(books) == n+3, "shape")
    for w, book in enumerate(books):
        require(book == generator(n, w), "source drift in " + str(w))
        require(len(set(book)) == len(book), "duplicate record")
        require(not any(conflict(a,b) for a,b in combinations(book,2)), "inconsistent")

    @lru_cache(None)
    def forced(book):
        return any(c[3] == 0 and set(c[2]) <= set(q) and
                   {x for x in q if x[1] == 1} <= set(c[1]) for c in book)

    @lru_cache(None)
    def menu(book, action):
        name, facts = action
        candidates = [(name, facts, (x,), x[1]) for x in facts]
        return frozenset(c for c in candidates if not any(conflict(c,d) for d in book))

    @lru_cache(None)
    def check(sign, depth, live, advice):
        if all(map(forced, live)):
            return sign
        if depth == 0:
            return not sign
        quantifier = any if sign else all
        def branch(action):
            menus = [menu(book, action) for book in live]
            if not all(menus):
                return not sign
            def listed(c):
                after = tuple((c,)+book for book,m in zip(live,menus) if c in m)
                return any(f == action and r == c and check(sign, depth-1, after, child)
                           for f, columns in advice for r, child in columns)
            return (all if sign else any)(listed(r) for r in frozenset.union(*menus))
        return quantifier(branch(f) for f in actions)

    a,b = tup(row["strategy2"]), tup(row["refutation1"])
    require(len(a) == 1 and a[0][0] == actions[0] and len(a[0][1]) == 2, "probe")
    for r,child in a[0][1]:
        require(len(child) == 1 and child[0][0] == actions[1+r[3]], "observation")
    require(len(b) == 3, "refutation")
    repairs = row["repairs"]
    require([tuple(x["delete"]) for x in repairs] == list(combinations(keys[12:], n)), "repairs")
    rejected = 0
    for e in repairs:
        ids = e["delete"]
        require(e["cost"] == n and all(book[i][3] == 1 for i in ids for book in books), "cost")
        live = tuple(tuple(c for i,c in enumerate(book) if i not in ids) for book in books)
        for sign,depth,advice in ((True,2,a),(False,1,b)):
            require(check(sign,depth,live,advice), "certificate rejected")
            require(not check(not sign,depth,live,advice), "opposite sign accepted")
            require(check(sign,depth,live,advice+advice), "duplicate advice")
        for i in range(len(b)):
            require(not check(False,1,live,b[:i]+b[i+1:]), "missing refuted filing")
            rejected += 1
        f, columns = a[0]
        for j, (r, child) in enumerate(columns):
            g, replies = child[0]
            for k in range(len(replies)):
                ch = ((g, replies[:k]+replies[k+1:]),)
                bad = ((f,columns[:j]+((r,ch),)+columns[j+1:]),)
                require(not check(True,2,live,bad), "omitted live continuation")
                rejected += 1
    return len(repairs), rejected


def run(path):
    with open(path) as file:
        rows = [json.loads(line) for line in file]
    require([r["factors"] for r in rows] == [2,4,6,8], "scales")
    n,bad = map(sum, zip(*(game(r) for r in rows)))
    print(n, "shared edits,", 2*n, "valid strategy/refutation replays,", bad, "mandatory omissions rejected")


if __name__ == "__main__":
    run(sys.argv[1])
