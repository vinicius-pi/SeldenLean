#!/usr/bin/env bash
# Run after research/run.sh. Write a fresh, bounded theorem closure to stdout.
set -euo pipefail
cd "$(dirname "$0")/.."
lake env leanexport research.Experiment -- \
  PrecedentLean.CloudPolicy.{checked_win,accepted,missing_reply,two_round_win} \
  PrecedentLean.RepairIndex.{transport,menu_exact,goal_exact,profile,reuse,verdict} \
  PrecedentLean.Trial.{concrete,eligible_exact} \
  propext Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod \
  Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight \
  String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam \
  autoParam semiOutParam outParam Quot Quot.mk Quot.lift Quot.ind
