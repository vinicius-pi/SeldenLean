"""Twenty-seven people read the same judgments. How much do they disagree, and what could it cost?

    python3 data/article6.py                     print the report
    python3 data/article6.py --upstream DIR      rebuild article6.csv from a clone of the source

Needs Python 3.9 and nothing else. See data/README.md.
"""
import argparse
import csv
import io
import json
import subprocess
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

TABLE = Path(__file__).with_name("article6.csv")
SOURCE = "786da0935e9d996edf5d33188ea5be9ea5b204ce"  # github.com/jamumford/ECHR_Article6_ADM_Ascribe


def load():
    """Map each judgment to the side that lost and to its readings, one per person.

    Every factor is a requirement of a fair trial. If it was met, that helps the State. If it was not,
    that helps the applicant. The State loses when the Court finds a violation.
    """
    judgments = {}
    with open(TABLE, encoding="utf-8", newline="") as f:
        for row in csv.DictReader(f):
            facts = {side: frozenset(filter(None, row[column].split("; ")))
                     for side, column in (("state", "met"), ("applicant", "not met"))}
            loser = "state" if row["outcome"] == "violation" else "applicant"
            judgments.setdefault(row["judgment"], (loser, {}))[1][row["reader"]] = facts
    return judgments


def worst_price(had):
    """The most citations any new dispute could need to distinguish one old case on every reading.

    `had` holds what each reader thinks the old loser had. An opinion gets past the old case on every
    reading iff no reader thinks the loser had everything it cites. The hardest dispute to write for
    is one whose facts no reader credits together, although some reader credits any fewer of them.
    So this is the size of the largest such set of facts.

    That is the price where there is one. A dispute whose facts some reader credits together cannot
    be won on that reading, whatever it cites. When the readers credit the loser with different facts,
    there is always a dispute like that which another reading leaves open.
    """
    facts = sorted(set().union(*had))
    together = lambda chosen: any(set(chosen) <= h for h in had)
    worst = 1  # a fact that no reader credits to the loser
    for size in range(2, len(facts) + 1):
        for chosen in combinations(facts, size):
            if not together(chosen) and all(together(set(chosen) - {f}) for f in chosen):
                worst = size
    return worst


def report():
    judgments = load()
    everyone = {name for _, readings in judgments.values() for name in readings}
    winner_of = {"state": "applicant", "applicant": "state"}
    readings = [(loser, r) for loser, rs in judgments.values() for r in rs.values()]
    shared = {j: v for j, v in judgments.items() if len(v[1]) > 1}
    by_all = [rs for _, rs in shared.values() if len(rs) == len(everyone)]
    versions = lambda rs, *sides: len({tuple(r[s] for s in sides) for r in rs.values()})

    where = Counter()
    for loser, rs in shared.values():
        where[versions(rs, winner_of[loser]) > 1, versions(rs, loser) > 1] += 1
    # In the model a court always gives a reason, and a reason is made of facts that helped the winner.
    reasoned = [(loser, {name: r for name, r in rs.items() if r[winner_of[loser]]})
                for loser, rs in judgments.values()]
    silent = len(readings) - sum(len(rs) for _, rs in reasoned)
    had = lambda pairs: [[r[loser] for r in rs.values()] for loser, rs in pairs if len(rs) > 1]
    price, without = (Counter(map(worst_price, had(pairs))) for pairs in (judgments.values(), reasoned))

    print(f"{len(readings)} readings of {len(judgments)} judgments by {len(everyone)} people\n")
    print("Do readers disagree?")
    print(f"  read by all {len(everyone)} people: {len(by_all)} judgments")
    print("  different accounts of the facts:",
          ", ".join(map(str, sorted(versions(rs, "state", "applicant") for rs in by_all))))
    print(f"  read by two people or more: {len(shared)} judgments")
    print(f"  everyone recorded the same facts: {where[False, False]}\n")
    print("What do they disagree about?")
    print(f"  only what the winner had: {where[True, False]}")
    print(f"  only what the loser had: {where[False, True]}")
    print(f"  both: {where[True, True]}")
    print(f"  facts recorded for the winner: {sum(len(r[winner_of[s]]) for s, r in readings)}")
    print(f"  facts recorded for the loser: {sum(len(r[s]) for s, r in readings)}\n")
    print("What is the most it could cost to distinguish the judgment on every reading, if it can be?")
    for citations, count in sorted(price.items()):
        print(f"  {citations} citation{'s' * (citations > 1)}: {count} judgments")
    print(f"  without the {silent} readings that record nothing for the winner: "
          + " and ".join(str(count) for _, count in sorted(without.items())) + "\n")
    print("Can the reading decide whether a new dispute gets past the judgment at all?")
    print("  yes, wherever the readers credit the loser with different facts: "
          f"{where[False, True] + where[True, True]} judgments")
    print(f"  without those {silent} readings: {sum(len(set(sets)) > 1 for sets in had(reasoned))}")


def rebuild(clone):
    """Write the table from the annotators' own files at the pinned commit, keeping the dates."""
    def read(name):
        out = subprocess.run(["git", "-C", clone, "show", f"{SOURCE}:{name}"], check=True,
                             capture_output=True)
        return out.stdout.decode("utf-8-sig")

    with open(TABLE, encoding="utf-8", newline="") as f:
        dates = {row["judgment"]: row["date"] for row in csv.DictReader(f)}
    design = csv.DictReader(io.StringIO(read("art6_angelic_design.csv")))
    factors = [row["Factor"] for row in design if row["Type"] == "Intermediate"]
    names = subprocess.run(["git", "-C", clone, "ls-tree", "-r", "--name-only", SOURCE,
                            "final_json_outputs"], check=True, capture_output=True, text=True).stdout
    rows = []
    for name in names.splitlines():
        outcome = "violation" if name.endswith("_vio_cases.json") else "no violation"
        for line in filter(str.strip, read(name).splitlines()):
            for judgment, votes in json.loads(line).items():
                met, not_met = ([f.strip() for f in factors if votes[f][side]] for side in (0, 1))
                if any(sum(votes[f]) for f in factors):
                    rows.append([judgment, dates[judgment], outcome, name.split("/")[2],
                                 "; ".join(met), "; ".join(not_met)])
    rows.sort(key=lambda row: (row[1], row[0], row[3]))
    with open(TABLE, "w", encoding="utf-8", newline="") as f:
        table = csv.writer(f, lineterminator="\n")
        table.writerow(["judgment", "date", "outcome", "reader", "met", "not met"])
        table.writerows(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--upstream", metavar="DIR", help="clone of the source dataset")
    clone = parser.parse_args().upstream
    rebuild(clone) if clone else report()
