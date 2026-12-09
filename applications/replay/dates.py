from datetime import datetime
import re
ENDPOINT = "https://hudoc.echr.coe.int/app/query/results"


def parse_metadata(raw, ids, provenance):
    if raw["endpoint"] != ENDPOINT or raw["corpus"] != provenance:
        raise ValueError("HUDOC metadata has different source or corpus provenance")
    requested = [case_id for batch in raw["batches"] for case_id in batch["ids"]]
    if len(requested) != len(set(requested)) or set(requested) != set(ids):
        raise ValueError("HUDOC requests must cover the exact pinned IDs once")
    rows = {}
    unresolved = {}
    for batch in raw["batches"]:
        found = set()
        for record in batch["rows"]:
            case = record["itemid"]
            if case not in batch["ids"] or case in found:
                raise ValueError(f"Unexpected HUDOC result ID: {case}")
            found.add(case)
            try:
                if "JUDGMENTS" not in record["documentcollectionid2"].split(";"):
                    raise ValueError
                day = datetime.fromisoformat(record["kpdate"]).date()
                if day != datetime.strptime(record["judgementdate"], "%d/%m/%Y %H:%M:%S").date():
                    raise ValueError
            except (KeyError, ValueError, TypeError):
                unresolved[case] = "MISSING_OR_INCONSISTENT_JUDGMENT_DATE"
                continue
            apps = record["appno"].split(";")
            if not all(re.fullmatch(r"[0-9]+/[0-9]{2}", n) for n in apps):
                unresolved[case] = "MISSING_OR_MALFORMED_APPLICATION_NUMBERS"
                continue
            rows[case] = (day, tuple(sorted({f"{int(n.split('/')[0])}/{n[-2:]}" for n in apps})))
        unresolved.update({case: "HUDOC_ID_UNRESOLVED" for case in set(batch["ids"]) - found})
    return rows, unresolved


def family_ids(metadata):
    """Use transitive joins of official application numbers among the corpus records."""
    parent = {case: case for case in metadata}

    def root(case):
        while case != parent[case]:
            parent[case] = parent[parent[case]]
            case = parent[case]
        return case

    app_owner = {}
    for case, (_, apps) in sorted(metadata.items()):
        for app in apps:
            a, b = sorted((root(case), root(app_owner.setdefault(app, case))))
            parent[b] = a
    return {case: root(case) for case in sorted(metadata)}
