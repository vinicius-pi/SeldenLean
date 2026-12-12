"""Generate a self-contained inspection page from the reviewed local files."""
from pathlib import Path
import json
import sys

S = Path(__file__).resolve().parent
evidence = S / 'evidence'
book = [json.loads(x) for x in (evidence/'repairs.jsonl').read_text().splitlines()]
page = (S/'viewer.html.in').read_text().replace('/*REPAIRS*/',json.dumps(book).replace('<','\\u003c'))
Path(sys.argv[1]).write_text(page)
