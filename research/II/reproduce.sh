#!/usr/bin/env bash
# Run from the checkout. The evidence directory is never overwritten.
set -euo pipefail
cd "$(dirname "$0")/../.."
S=research/II
out=.lake/build/lib/lean/research/II
dest=${1:?supply a fresh absolute results directory}
[[ "$dest" = /* ]]
mkdir "$dest"
sha256sum -c "$S/evidence/protocol.sha256"
lake build
lake test
bash "$S/build.sh"
bash "$S/export.sh" >"$dest/II.ndjson"
(cd "$dest" && sha256sum II.ndjson) | cmp - "$S/evidence/export.sha256"
lake env lean --run "$S/Bundle.lean" > "$dest/repairs.jsonl"
cmp "$dest/repairs.jsonl" "$S/evidence/repairs.jsonl"
python3 -B "$S/check_bundle.py" "$dest/repairs.jsonl" >"$dest/bundle-audit.txt"
"${RUSTC:-rustc}" --edition 2021 -O "$S/census.rs" -o "$dest/census"
python3 "$S/timed.py" "$dest/census" > "$dest/census.csv" 2> "$dest/census-time.json"
cmp "$dest/census.csv" "$S/evidence/census.csv"
python3 "$S/timed.py" "$dest/census" --slice > "$dest/slice.csv" 2> "$dest/traceTime"
head -n -1 "$dest/traceTime" > "$dest/trace"
tail -1 "$dest/traceTime" > "$dest/rust-slice-time.json"
python3 "$S/timed.py" python3 -B "$S/oracle.py" "$dest/trace" >"$dest/oracle.txt" 2>"$dest/oracle-time.json"
python3 "$S/timed.py" "$out/checks" "$dest/trace" >"$dest/lean-slice.txt" 2>"$dest/lean-slice-time.json"
python3 "$S/timed.py" "$out/trial" audit >"$dest/chains.txt" 2>"$dest/audit-time.json"
python3 "$S/timed.py" "$out/validate" > "$dest/validated.csv" 2>"$dest/validated-time.json"
for report in oracle.txt bundle-audit.txt lean-slice.txt chains.txt validated.csv; do
    cmp "$dest/$report" "$S/evidence/$report"
done
python3 "$S/timed.py" "$out/replay" > "$dest/ablation.csv" 2>"$dest/ablation-time.json"
python3 "$S/timed.py" "$out/trial" > "$dest/benchmark.csv" 2>"$dest/benchmark-time.json"
python3 -B "$S/analyze.py" "$dest" "$dest/summary.json"
echo "New data and proof export in $dest. Run Lake's paranoid check separately."
