"""Render the optional reference catalogue from compiled Lean declarations."""
import argparse
from collections import defaultdict
import hashlib
from html import escape
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PROBE = """import Lean
import Blueprint.Inventory
open Lean Elab Command
run_cmd do
  for n in #[NAMES] do
    let d ← getConstInfo n
    let some proof := d.value? true | throwError "missing proof body {n}"
    logInfo m!"AX|{n}|{← Lean.collectAxioms n}"
    for (kind, term) in [("type", d.type), ("proof", proof)] do
      for ref in term.getUsedConstants do
        logInfo m!"EDGE|{n}|{kind}|{ref}"
"""


def page(title, body):
    return f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{escape(title)} · SeldenLean</title><link rel="stylesheet" href="reference.css"></head>
<body><header><nav aria-label="Reference guides"><a href="index.html">Blueprint</a> ·
<a href="portfolio.html">157-target portfolio</a></nav></header><main><h1>{escape(title)}</h1>
{body}</main></body></html>"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    catalogue = json.loads((ROOT / "Blueprint/inventory.json").read_bytes())
    portfolio = json.loads((ROOT / "comparator.json").read_bytes())["theorem_names"]
    by_name = {row["declaration"]: row for row in catalogue}
    if len(by_name) != 105 or len({r["id"] for r in catalogue}) != 105 or len(catalogue) != 105:
        raise ValueError("Expected 105 distinct entries")
    if set(by_name).intersection(portfolio) or len(set(portfolio)) != 157:
        raise ValueError("Unexpected portfolio membership")
    subprocess.run(["lake", "build", "Blueprint.Inventory"], cwd=ROOT, check=True)
    probe = PROBE.replace("NAMES", ", ".join("`" + name for name in by_name))
    run = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, input=probe,
                         capture_output=True, text=True, encoding="utf8")
    if run.returncode:
        raise RuntimeError(run.stdout + run.stderr)
    edges = sorted(line.split("EDGE|", 1)[1] for line in run.stdout.splitlines() if "EDGE|" in line)
    actual = {}
    for line in run.stdout.splitlines():
        if "AX|" in line:
            name, values = line.split("AX|", 1)[1].split("|")
            actual[name] = sorted(v.strip() for v in values.strip("[]").split(",") if v.strip())
    if actual != {n: sorted(r["axioms"]) for n, r in by_name.items()}:
        raise ValueError("Catalogue axiom inventory changed")
    shape = hashlib.sha256(("\n".join(edges) + "\n").encode()).hexdigest()
    if shape != (ROOT / "Blueprint/references.sha256").read_text().strip():
        raise ValueError("Elaborated reference inventory changed")
    direct = defaultdict(set)
    for edge in edges:
        name, kind, ref = edge.split("|")
        if name != ref and ref in by_name:
            direct[name, kind].add(by_name[ref]["id"])
    pieces = ["<p>This catalogue covers 105 historical statements about reasons, case bases and finite benchmarks. "
              "Each entry records its statement, transitive axioms and references to other catalogue entries. "
              "42 entries use Classical.choice. The separate portfolio covers games and shared repair.</p>",
              "<details><summary>Jump to an entry</summary><p>" + " · ".join(
                  f'<a href="#{r["id"]}">{r["id"]}</a>' for r in catalogue) + "</p></details>"]
    for n, row in by_name.items():
        entry = f'<section id="{row["id"]}"><h2>{row["id"]} <code>{escape(n)}</code></h2>'
        entry += f'<pre><code>{escape(row["signature"])}</code></pre><p>Axioms: {", ".join(actual[n]) or "none"}.</p>'
        for kind in ("type", "proof"):
            if ids := sorted(direct[n, kind]):
                entry += f'<p>Direct {kind} references: ' + ", ".join(f'<a href="#{i}">{i}</a>' for i in ids) + ".</p>"
        pieces.append(entry + "</section>")
    out = args.output
    out.mkdir(parents=True, exist_ok=True)
    (out / "index.html").write_text(page("Theorem Blueprint", "\n".join(pieces)), encoding="utf8", newline="\n")
    specs = {}
    import re
    for path in ("GameStatements", "PublicSpec"):
        text = (ROOT / "PrecedentLeanTest" / (path + ".lean")).read_text(encoding="utf8")
        for m in re.finditer(r"^theorem Statement\.([\w.]+)\b(.*?) := by\n  apply _root_\.([\w.]+) <;> assumption$", text, re.M | re.S):
            specs[m[3]] = m[2].strip()
    if set(specs) != set(portfolio):
        raise ValueError("Portfolio specification mismatch")
    entries = ["<p>These are the 157 independently stated comparison targets. Each signature is shown in its source namespace. "
               "Their collective axiom set is propext and Quot.sound.</p>"]
    for i, name in enumerate(portfolio, 1):
        entries.append(f'<section id="p{i}"><h2>{i}. <code>{escape(name)}</code></h2><pre><code>{escape(specs[name])}</code></pre></section>')
    (out / "portfolio.html").write_text(page("Compared statements", "\n".join(entries)), encoding="utf8", newline="\n")
    (out / "reference.css").write_bytes((ROOT / "Blueprint/reference.css").read_bytes())
    print(f"Rendered {len(catalogue)} catalogue entries and {len(portfolio)} portfolio statements; {len(edges)} references.")


if __name__ == "__main__":
    main()
