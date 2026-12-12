"""Independent width-one fixture evaluator and exact coverage audit (Python 3.10+)."""
import ast
import itertools
import re
import statistics
import sys
from pathlib import Path


def filing(i):
    factors = (int(i == 2), 10 + 2*i, 11 + 2*i)
    return frozenset(itertools.product("PD", factors))


def docket(world, copies):
    cases = []
    for i, side, b in itertools.product(range(3), "PD", range(2)):
        preferred = "P" if i == world or (i == 2 and world == 0) else "D"
        other = "P" if side == "D" else "D"
        pin = side, 10 + 2*i + b
        cross = other, 10 + 2*i + (1-b if side == "D" else b)
        facts = {pin, cross}
        if other != preferred:
            facts.add((other, int(i == 2)))
        cases.append((pin, frozenset(facts)))
    return cases + [cases[2]] * copies


def covered(history, first=2):
    # Check every legal reply for each fixed world. The action map is
    # shared across worlds and reads only the public ruling.
    facts = filing(first)
    replies = [r for r in facts if not any(
        old[0] != r[0] and old in facts and r in old_facts
        for old, old_facts in history)]
    if not replies:
        return False
    if first != 2:
        return set(replies) == {("P", 0)}
    moves = {("P", 1): 0, ("D", 1): 1}
    return all(r in moves and covered(history + [(r, facts)], moves[r]) for r in replies)


def oracle(n):
    worlds = [docket(w, n) for w in (0, 1)]
    keys = [i for i in range(12+n) if all(w[i][0][0] == "D" for w in worlds)]
    return {(n, d): all(covered([c for i, c in enumerate(w) if i not in d])
                        for w in worlds)
            for m in range(3) for d in itertools.combinations(keys, m)}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def audit(file):
    results, times = {}, {}
    for line in Path(file).read_text().splitlines():
        if line.startswith("result "):
            match = re.fullmatch(r"result (\d+) (\[.*\]) (\d+) (true|false)", line)
            if not match:
                raise ValueError(line)
            n, d, cost, value = match.groups()
            key = int(n), tuple(ast.literal_eval(d))
            require(key not in results and len(key[1]) == int(cost), line)
            results[key] = value == "true"
        elif line.startswith("time "):
            _, n, rep, mode, phase, misses, ns = line.split()
            key = int(n), int(rep), mode, int(phase)
            require(key not in times and int(ns) > 0, line)
            times[key] = int(misses), int(ns) / 1e6
    sizes = (2, 8, 24)
    modes = ("direct", "exact", "indexed", "invalidate")
    expected = {k: v for n in sizes for k, v in oracle(n).items()}
    require(results == expected, "unexpected edits, missing outputs or oracle disagreement")
    require(set(times) == set(itertools.product(sizes, range(5), modes, range(2))),
            "incomplete or extra timing samples")
    print(file, "independent oracle agreement", len(results), "accepted", sum(results.values()))
    print("copies arm phase misses median_ms min_ms max_ms")
    for n in sizes:
        for mode, phase in itertools.product(modes, range(2)):
            samples = [times[n, i, mode, phase] for i in range(5)]
            misses, ms = zip(*samples)
            require(len(set(misses)) == 1, "unstable miss count")
            print(n, mode, phase, misses[0], *(f"{x:.3f}" for x in
                  (statistics.median(ms), min(ms), max(ms))))


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise SystemExit("supply one or more full trial logs")
    for path in sys.argv[1:]:
        audit(path)
