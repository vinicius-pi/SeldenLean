#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake env leanexport research.II.Decide -- \
  PrecedentLean.Language.{exact,exact_inclusion,witness,structural,coarsest,transfer,complete,match_iff,exact_edges,certified,different} \
  PrecedentLean.Fixtures.{real_change,merge,outcome_insufficient,consequential} \
  PrecedentLean.Power.{clean,enabled,faithful,ongoing,good,collapse,success,failure,height,rigid} \
  propext Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod \
  Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight \
  String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam \
  autoParam semiOutParam outParam Quot Quot.mk Quot.lift Quot.ind
