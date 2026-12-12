# Replaying one public strategy after record edits

Given a checked strategy, can we change historical records without checking
the whole strategy again? **Yes, under a sufficient condition.** For every
live reading, compare the goal bit and the legal reply menu of each allowed
filing after the edit. If they agree, the *same positive certificate* has the
same checker verdict at any fixed finite horizon. This is stronger than
preservation of the existence of a strategy.

This experiment extends SeldenLean commit
`4fb3d0a1056180f3682c166888ce7f63c4ec52eb`. It is an optional research
target. The release library, comparator inventory and dependencies are unchanged.

## Reproduce

Use Linux with the repository's Lean 4.35.0 toolchain and Python 3.10+.
From the SeldenLean root, run the following in Bash.

```sh
set -eo pipefail
sha256sum -c research/evidence/inputs.sha256
out=$(mktemp -d)
bash research/run.sh | tee "$out/trial.log"
lake env lean research/Controls.lean
python3 research/audit.py "$out/trial.log" research/evidence/{trial,replay}.log
python3 -B research/test_audit.py
bash research/export.sh > "$out/research.ndjson"
lake check --paranoid --from-export "$out/research.ndjson"
```

The last step needs a functioning Linux sandbox. In the tested Cloud image,
run it in the outer executor with the approved temporary mounts described in
the Cloud startup instructions. Each main module can also be checked separately
with `lake env leanchecker --fresh research.Policy` and likewise for
`research.RepairIndex` and `research.Experiment`. For a shorter development
run use `bash research/run.sh --development` and omit the full-corpus audit.

To exercise local review with sibling deep-mason and DeepLodge checkouts,
use the Lodge environment after building SeldenLean. Supply a fresh output path.

```sh
/workspace/lab/lodge/bin/python -B research/handoff.py "$out/handoff"
```

DeepLodge checks the command pattern and stage path. Mason binds a local
fixture to this checkout as a Lake dependency and runs the compiler on the
actual policy and a copy with a deliberately false theorem. The former enters
review, the latter is blocked. The fixture also checks a denied command,
out-of-scope write, changed digest and rejection of plain stdout as execution
evidence. It performs no model invocation, publication or remote work.
These are local checks. The stage digest does not cover imported modules.

## The decision

Both readings start live. The first action is Capture.probe. Only complete
public rulings may be observed. A ruling both filters the readings and becomes
precedent. Width one limits the ratio of a reply. The two rounds include the probe.

| Observed ratio | Remaining reading | Second filing | Reply | Target |
|---|---|---|---|---|
| Plaintiff 1 | false | Capture.pool[0] | Plaintiff 0 | reached |
| Defendant 1 | true | Capture.pool[1] | Plaintiff 0 | reached |

The earlier `epistemic_horizon_penalty` establishes one round is insufficient
and the goal is initially false. Policy.lean supplies explicit pruned advice.
It derives the win from acceptance using `check_sound` and `search_exact`
on the original dockets. Removing the first response branch fails the check.
The separate Probe.identifying_loses and domino_two_rounds results illustrate
how another probe's persistent effect can destroy a guarantee. These examples
have different dockets. They do not imply that information alone is harmful.

## What the new proof covers

- **transport** inducts on the horizon. It carries a successful public filing
  and each listed response through matching menus. The survivor lists agree
  and the library's profile_step preserves the relation after appending the
  same ruling. The goal bit handles early termination. No hidden-world action
  selector is introduced.
- **menu_exact and goal_exact** connect the index to SharedRepair.retained.
  Enumerate replies on an empty docket so an edit may enable a previously
  blocked reply. Store all conflicting occurrence IDs per reply and all
  supporting IDs per goal. A reply survives when all blockers are deleted.
  A goal survives when at least one supporting occurrence remains. This uses
  per-reading consistency of Family. Keys with identical content remain distinct.
- **profile, reuse and verdict** compose those facts. Equal indexed results
  suffice for literal advice reuse. Symmetry gives equality of the checker
  Boolean for positive advice. Rejection says nothing about other strategies.
  The proof covers arbitrary edit lists. Eligibility, distinctness and budget
  for the experiment are independently characterized by eligible_exact.
- **concrete** instantiates the theorem on the two-reading family extended by
  two copies of guard 2. Removing keys 12 and 13 preserves the uniform win.
  **cost_collision** gives two eligible, equally costly edits. Removing key 2
  preserves acceptance and removing key 3 breaks it. Edit cost alone is unsafe.

The index is scoped to one fixed family, pool, cap, goal, side, horizon and
advice. Caches are local to a measurement and are discarded on a context
change. The theorem certifies the reuse rule. The timing harness and Python
auditor are ordinary programs. The run does not certify arbitrary serialized
cache entries, persistent storage, or external legal interpretations.

## Measurements and counterexamples

[Protocol](PROTOCOL.md) and [raw results](evidence/summary.txt). Median times in
milliseconds over five native runs per arm, rotating order. The first batch
includes index construction and cache misses. Both batches include validation
and in-memory output of keys, costs and verdicts. Printing, compilation,
generation of the common inputs and separate audit checks are outside the timer.

| Added duplicate records | Edits | Accepted | Profiles | Direct first | Exact first | Indexed first | Rebuilt second | Exact repeat | Indexed repeat |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 37 | 7 | 16 | 21.318 | 21.383 | 10.243 | 10.483 | 0.013 | 0.239 |
| 8 | 106 | 46 | 16 | 100.900 | 98.978 | 19.227 | 19.766 | 0.052 | 0.759 |
| 24 | 466 | 326 | 16 | 980.586 | 946.537 | 46.097 | 46.644 | 0.666 | 3.371 |

On the largest first batch the ratio of medians was 21.3×. A clean rebuild
on the same host gave 926.136 / 46.970 ms, or 19.7×. The exact cache was
faster on repeated identical requests. The unextended control had **22 edits
and 22 profiles**, so indexing provided no sharing there. Both caches use
linear lists. These sizes are correlated tests of duplicate-heavy histories,
not evidence of a general speedup. The next experiment should measure profile
collisions in independently sourced, nonduplicated families before optimizing.

All 609 decisions in each run matched both direct Lean checking and a separate
Python evaluator of the fixed width-one policy. The evaluator independently
generates the dockets, conflicts, candidate replies and legal edits. It was
written after the initial run and is a regression check. The full audit also
requires all 120 timing entries per log. The experiment does not estimate
prediction accuracy or time to discover a minimum repair.

The additional static repair control uses the existing alignment theorems.
Swapping key identities in one reading preserves its multiset but raises the
minimum shared deletion cost from one to two. The solver actually returned
([1], [0]) and ([0, 1], [0]) respectively at the minimum budgets.

## Assurance and comparison

A clean source archive and the working checkout produced byte-identical
exports of the twelve theorem roots listed in export.sh. All six bundled
kernels accepted that export with propext and Quot.sound. See the
[export digest](evidence/export.sha256) and [kernel log](evidence/kernels.txt).
The separate Controls module was checked by Lean. Independent statement
comparison applies to the original 157 targets only. This replay used a fresh
build directory on the same machine, with the same toolchain.

The contribution here is scoped to the existing Selden formalization.
CapturePolicy.profile_game_iff already preserved the winning predicate.
Transport of the supplied advice plus the record-key implementation is the
additional result in this candidate. There are close precedents for its
general techniques.

| Primary source | Relationship and boundary |
|---|---|
| [Horty and Bench-Capon, 2012](https://www.horty.umiacs.io/articles/2012-ail-tbc.pdf) | Factor-based constraint and consistency motivate the underlying case model. Here the query concerns a fixed observation-dependent strategy across edited readings. |
| [Alur et al., 1998, author abstract](https://www.cis.upenn.edu/~alur/Concur98.html) | Alternating simulation treats adversarial moves and refinement. We use a stricter sufficient test with literal reply equality and unchanged advice. |
| [Darwiche and Marquis, 2002](https://arxiv.org/abs/1106.1819) | Offline compilation, conditioning and amortized queries are established techniques. This implementation stores conflict and support IDs and charges compilation to the first batch. |
| [Gelada et al., 2019](https://arxiv.org/abs/1906.02736) | Latent MDP representations relate rewards and transitions to policy value. Our test uses exact legal menus and Boolean reachability against all permitted responses. |

This bounded review leaves external novelty open. A claim of priority would
require a broader comparison with incremental game solving, proof caching,
contingent planning and dynamic legal reasoning.
