# Reviewing Selden I and II

Both campaigns extend SeldenLean at `4fb3d0a1056180f3682c166888ce7f63c4ec52eb`.
This checkout already includes the research directory. Skip the archive copy
step when following the [Selden II reproduction guide](../research/II/REPRODUCE.md).

| Campaign | Start here | Evidence |
| --- | --- | --- |
| I | [Reuse rule and replay](../research/README.md) | [Trial summary](../research/evidence/summary.txt) |
| II | [Equivalence and separation](../research/II/README.md) | [Census summary](../research/II/evidence/summary.json) and [repair records](../research/II/evidence/repairs.jsonl) |

## Review the saved evidence

Run from the repository root with Python 3.10+ and GNU coreutils.
These checks audit the recorded results and regenerate the offline explorer.
The linked campaign guides cover recompilation and proof checking.

```bash
set -e
sha256sum -c research/evidence/inputs.sha256
sha256sum -c research/II/evidence/protocol.sha256
python3 -B research/test_audit.py
python3 -B research/audit.py research/evidence/{trial,replay}.log
python3 -B research/II/analyze.py
python3 -B research/II/check_bundle.py research/II/evidence/repairs.jsonl
out=$(mktemp -d)
python3 -B research/II/viewer.py "$out/Selden-II-explorer.html"
echo "$out/Selden-II-explorer.html"
```

## Archive provenance

The second archive includes all 20 research files from the first and adds
49 under `research/II/`. Git stores the shared files once. The original
archives also contain integrity manifests and generated proof exports.
The second includes a start page in Markdown and the generated explorer.
Check an original download against these SHA-256 digests.

```text
918fd4635508966c1a17a5ee3d399091815bda2081e04334532275df95a6c150  Selden1.zip
85370391ef42beda1ff6215c665bd603ab3d2bebb6b84fd326ba307aa39284d5  Selden-II.zip
```

After building each campaign, regenerate the exports with
[export.sh](../research/export.sh) and [II/export.sh](../research/II/export.sh).
Compare them with the [first](../research/evidence/export.sha256) and
[second](../research/II/evidence/export.sha256) export digests.
The handoff receipts describe local tests with deep-mason and DeepLodge.
They do not certify a hosted run or merge.
