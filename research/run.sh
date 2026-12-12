#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build PrecedentLean:static
out=.lake/build/lib/lean/research
mkdir -p "$out"
for name in Policy RepairIndex Experiment; do
  lake env lean -o "$out/$name.olean" -c "$out/$name.c" "research/$name.lean"
done
lake env leanc -O2 -o "$out/trial" "$out"/{Policy,RepairIndex,Experiment}.c .lake/build/lib/libPrecedentLean_PrecedentLean.a
"$out/trial" "$@"
