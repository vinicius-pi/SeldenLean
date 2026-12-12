#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build PrecedentLean:static
out=.lake/build/lib/lean/research
mkdir -p "$out/II"
src=(Policy RepairIndex II/Language II/Edges II/Examples II/Power II/Decide II/Chains)
objs=()
for name in "${src[@]}"; do
  lake env lean -o "$out/$name.olean" -c "$out/$name.c" "research/$name.lean"
  objs+=("$out/$name.c")
done
for main in Trial Checks Replay Validate; do
  lake env lean -o "$out/II/$main.olean" -c "$out/II/$main.c" "research/II/$main.lean"
  lake env leanc -O2 -o "$out/II/${main,,}" "${objs[@]}" "$out/II/$main.c" .lake/build/lib/libPrecedentLean_PrecedentLean.a
done
