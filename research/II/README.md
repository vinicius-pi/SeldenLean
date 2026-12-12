# Selden II · When different histories admit exactly the same certificates

**Result.** At a fixed finite horizon, exact equivalence for the existing
`CapturePolicy.check` can identify exponentially many distinct legal profiles.
There is an executable, proved decision procedure. When two languages differ,
a second procedure produces a concrete strategy or refutation that separates
them. This is a statement about Selden's finite model with public filings and
full public rulings. It says nothing about the distribution of actual courts.

The optional research tree extends SeldenLean
`4fb3d0a1056180f3682c166888ce7f63c4ec52eb`. None of the release library,
its 157-target inventory, Mason or Lodge needs to be changed. Start with
[the proof of the general family](Power.lean), [the executable criterion](Decide.lean)
and [the complete per-repair data](evidence/repairs.jsonl). For reproduction
and artifact boundaries see [REPRODUCE.md](REPRODUCE.md).

## What the quotient preserves

Take one fixed game G, including the width, reusable pool, target and side.
A position X gives a list of surviving interpretations and their individual
dockets. For horizon h the observable object is the pair of functions

    (v, a) ↦ CapturePolicy.check G.k G.P G.q G.s v h X.W X.D a

where v ranges over both Booleans and a over **all** values of Advice at h.
Equality includes rejected certificates, arbitrary ordering, extra rows,
duplicates, impossible rulings and missing continuations. Advice is typed.
Malformed external bytes and invalid Lean Case constructions are outside this
domain. For empty beliefs the result follows the source checker's vacuous
terminal rule. Every experimental root and every reachable successor is live.

A public deletion set is chosen once, before play. Occurrence identifiers
and unit costs stay outside the equivalence class. A shared policy sees only
the public transcript. A ruling filters out inconsistent interpretations and
is prepended to the docket in every survivor. The same policy must work
across every live world and possible response. No per-world repair or policy
is chosen after seeing the hidden interpretation. At positive nodes the
literal checker allows several alternatives in a row list. The experimental
winning policy selects exactly one filing at each decision.

The experiment reuses `Supports` from `PrecedentLean/Paraconsistent.lean`.
The case must have the target side, its ratio must be a subset of the target,
and the target's opposing factors must be a subset of the case facts.
The exact predicate on the current docket is `ParaForced`. Reduction to an
existential supporting case in accelerated code relies on consistency.
Appending a legal reply preserves consistency.

### Why aligning public branches works

Project the histories along the same filing and complete public ruling.
Recompute the surviving readings at each step. At positive depth, first check
whether all surviving readings have already reached the goal. If so, every
positive certificate works. The remaining cases follow these rules.

* In a winning game, retain each admissible, universally playable filing for
  which all replies win. For each such filing keep **every** reachable reply
  and its child language.
* In a losing game, retain every admissible, universally playable filing.
  Keep **all** its losing replies and their child languages. A refutation
  needs one of these replies per filing. With no playable filing every
  refutation succeeds.
* At depth zero the terminal bit determines both languages. The opposite
  polarity of a winning or losing position has no accepted advice by
  `check_sound`, and `tree_complete` supplies a witness for the live sign.

The alignment preserves correlations by recomputing successors before
merging. Merely pooling the root menus can destroy those correlations.
The number of worlds offering a reply may change while its public obligations
are unchanged. This is the source of the compression.

[Language.lean](Language.lean) proves both directions of a one-way
inclusion criterion. For strategies, keep just one filing and vary one
reply continuation, filling all others with complete trees. For refutations,
remove a filing from a full tree and optionally restore one reply with a
varied child. Recurse on the changed child. These finite tests suffice for
arbitrarily long lists of advice. Testing both directions and both signs
gives `Language.exact`. `Language.witness` replays the returned literal pair.
`coarsest` means every sound cache partition refines language equality.
It gives no minimum byte encoding or polynomial time bound.

[Edges.lean](Edges.lean) proves that equality of the two labelled branch
structures, interpreted extensionally, is equivalent to the same criterion.
[Decide.lean](Decide.lean) proves `equivalent G X Y h = true ↔ Same G X Y h`
and `different`, guaranteeing a separating witness on false. This decision
works on the original dockets without normalized profile data. Witness
generation can grow rapidly with horizon and branching. At a fixed horizon
observationally equivalent histories cannot be separated by this checker.

## A family of size 2ⁿ in one class

For every bit vector u indexed by i = 0,…,n−1, [Power.lean](Power.lean)
constructs a legal width-one filing with common plaintiff factor P0,
fresh plaintiff factors P1 through Pn and opposing factors D0 and D1.
Two distinct P0 precedents each defeat one opposing factor. Neither covers
both opposing factors, so the target is initially unforced.

Reading 0 permits every fresh reply. Reading 1 permits fresh reply i
exactly when uᵢ = 1. The n further readings j = 0,…,n−1 permit i exactly
when i < j. A single additional adverse record in each restricted reading
encodes the blocked set. The public filing stays playable via P0. Across
all readings the public replies are exactly those of reading 0. After
each public reply, every survivor has the same forcing test for that new
case. No old record already supports either target.

| Kernel result | Meaning |
|---|---|
| `clean`, `ongoing`, `good` | Consistent dockets with no repeated cases, no initial victory and a playable filing |
| `enabled`, `faithful` | Each bit is recovered from a real legal reply in reading 1 |
| `height`, `rigid` | The multiset of fresh reply incidence counts recovers every bit |
| `collapse` | All u and v give the same two complete certificate languages at horizon one for each fixed target choice |
| `success`, `failure` | The broad target wins. The narrow target loses for n ≥ 1 |

The fresh column counts are n − i + uᵢ. They are already nonincreasing
in i. Any permutation preserving their multiset therefore preserves the
sorted list and recovers u. Permuting worlds leaves each count unchanged.
This rules out an explanation by relabelling the readings and fresh replies.
The common reply is present in all n+2 readings, strictly more than any
fresh one. The theorem about permutations is stated for the fresh columns.
The parameterized family permits repeated *world profiles* for threshold
vectors. Removing all n+1 thresholds still leaves 2ⁿ − n − 1 choices,
each with distinct world menus. This last count is a combinatorial corollary.

The broad and narrow targets are separate games. Each has only one filing
and one round. The exponential factor compares distinct fine profiles to
one language class. It gives no exponential running-time guarantee and
does not require an exponentially large input to describe a single game.

## Two-round test with public repair identities

[Chains.lean](Chains.lean) separately extends the two-interpretation capture
game with 2n fresh factors and 2n adverse shared keys. Key 12+i blocks
fresh reply i in the variable reading. All half-size deletions are tested.
The fixed readings use complementary chains. After P1 the first capture
filing wins, after D1 the second wins. All surviving readings observe the
same ruling. The fixed readings cover every fresh reply on the winning
branch. Deletion changes the variable menu there, yet adds no new public
obligation. The original docket has no repeated cases within a reading.

| Fresh factors | Edits and distinct labelled profiles | Paired classes | Degree multisets | Profiles with all readings distinct | Degree multisets in that subset |
|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 1 | 1 | 0 | 0 |
| 4 | 6 | 1 | 3 | 3 | 2 |
| 6 | 20 | 1 | 7 | 16 | 6 |
| 8 | 70 | 1 | 19 | 65 | 18 |

Each size is a separate game. The two-factor case was used for development.
The other sizes are scaling checks. A distinct degree multiset is a sufficient
witness of difference. Equal multisets may conceal additional differences.
The eight-factor count of 18 is a lower bound for the restricted subset.
At each size [Validate.lean](Validate.lean) compared **every** edit to
the first with the proved decision procedure, separately at horizons 1 and 2.
This includes four self comparisons at each horizon. Execution was native
Lean, without using the optimized codes to decide agreement. [Check the
results](evidence/validated.csv). Each of the 98 public edit sets retained
its own ordered keys and cost. The independent Python replay checked both
certificates for each edit and rejected 1,906 omissions of required rows or
continuations. The original positive and negative outcomes stay fixed in
this particular family.

A separate kernel-checked control `Fixtures.consequential` starts losing at
horizon two. Deleting shared adverse key 0 restores a win with the actual
two-round policy. One round still fails, and removing the probe still loses.
`outcome_insufficient` and the [executable witness](evidence/lean-slice.txt)
show that identical winning outcomes need not admit the same advice.
The width-two control used the alignment family with the defendant target
and found 42 replayable separators among 64 ordered comparisons. The
initial plaintiff-target run yielded only agreements, so this additional
target was selected as an exploratory control. Width two was never pooled
into the primary census.

## Exhaustive finite census

The [frozen protocol](PROTOCOL.md) fixes two labelled worlds, two distinct
ordered records per world, binary side, two factors per side, nine two-sided
fact sets, 24 singleton-ratio records and 424 consistent histories per world.
For each side, 179,776 original pairs expand to 287,088 legal
history-and-edit combinations. Removing record order gives 44,944 original
pairs and 45,521 post-edit docket pairs. Shared deletion eligibility is
checked **before** forgetting order. Keys are retained in the repair
experiment and counted by multiplicity in the census.

The 130 pools of size zero through three, nine targets, two sides and
four horizons give 9,360 cells. The weighted total is 2,687,143,680.
This counts repeats of a game under different tasks and edit assignments.
There were 1,893,304 labelled profile occurrences per horizon. No independent
sampling or significance estimate is implied.

| Horizon | Classes, all | Strict inputs | Strict classes | Strict winning inputs | Strict winning classes | Winning inputs in a shared strict class |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 4,680 | 0 | 0 | 0 | 0 | 0 |
| 1 | 32,112 | 461,656 | 22,720 | 256 | 66 | 228 |
| 2 | 110,990 | 461,656 | 101,656 | 270 | 178 | 128 |
| 3 | 115,614 | 461,656 | 105,096 | 270 | 214 | 84 |

Counts sum over cells within each horizon. The additional strict filter
counts only nonconstant languages, quotients the swap of worlds, requires
two different world profiles, neither initially forced, and every filing
playable in both worlds. This is an exploratory breakdown. At horizon two
128 of 270 winning profile occurrences are in shared classes across 36
cells. At horizon three the number drops to 84. The great majority of the
small universe loses. Pooling all outcomes conceals the smaller amount of
sharing on successful strategies. At horizon zero all languages are constant.

The [Rust enumerator](census.rs) interns complete ordered edge vectors with
full key equality. A case index uniquely determines the filing in this
grammar. The 64-bit partition checksum is diagnostic only. The [Python
oracle](oracle.py) uses sets and structural recursion. Its comparison covers
23,544 rows for one target, both sides, every horizon and the first, middle
and last pool of each size where available. [Checks.lean](Checks.lean)
independently realizes every profile in this slice from actual legal dockets,
compares labels, checks the packed advice on both signs and checks missing
rows. The 15,780 rejections are expected. Removing a row need not change
a constant language. The remaining census is machine enumeration under the
stated finite grammar. Neither Rust nor the optimized encoder is itself
kernel-verified. See [all cells](evidence/census.csv) and [totals](evidence/summary.json).

## Timing and cost of verification

The main experiment uses one intact two-round strategy and one intact
one-round refutation per edit. Per-size medians are milliseconds over five
rotated cycles. The cold batch includes building the selected index, computing
each key, checking both certificates on each miss, and materializing
(edit IDs, cost, verdicts). Each cache has a fixed source, game, horizons
and advice batch. Warm queries repeat that batch. Invalidation discards
the cache and rebuilds it from the same source. The separate stale-edit
test exercises a changed source state. There is no production cache
invalidation service in this prototype.

| Factors | Raw direct | Exact edit cache | Selden I profile cache | Paired code | Rebuilt code | Warm exact | Warm code |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 18.623 | 19.443 | 20.862 | 12.074 | 11.857 | 0.00084 | 0.421 |
| 4 | 186.733 | 207.748 | 188.550 | 37.614 | 37.126 | 0.00164 | 2.912 |
| 6 | 1,908.702 | 1,903.223 | 1,866.395 | 121.812 | 120.415 | 0.00312 | 20.137 |
| 8 | 17,352.413 | 17,230.974 | 17,351.383 | 365.980 | 374.779 | 0.01487 | 117.772 |

The 47.4× ratio in the last row is relative to raw interpretation.
It benefits from avoiding repeated recomputation of retained dockets,
consistency and reply generation. Each edit has a distinct profile.
The paired code has one miss in each cold or rebuilt batch. Exact edit
caching wins for repeated identical requests. The Selden I mode uses
its profile keys with both signs checked on misses. Selden I's original
proof covered the positive transport direction.

### A stronger baseline

In an additional comparison both engines start with the same indexed
menus. [Replay.lean](Replay.lean) evaluates supplied certificates directly
on those profiles, or compiles the two complete codes and evaluates the
supplied certificates once per class. The wider workload contains the intact
pair plus variants missing selected final responses and the refutation rows.
Each cell includes index construction. Five repetitions alternate order.

| Factors | Pairs | Direct indexed ms | Grouped ms | Direct / grouped |
|---:|---:|---:|---:|---:|
| 2 | 1 | 1.849 | 2.131 | 0.87× |
| 2 | 8 | 2.436 | 2.181 | 1.12× |
| 4 | 1 | 4.129 | 6.399 | 0.65× |
| 4 | 16 | 11.913 | 6.411 | 1.86× |
| 6 | 1 | 16.815 | 35.185 | 0.48× |
| 6 | 16 | 93.738 | 38.414 | 2.44× |
| 8 | 1 | 53.367 | 168.363 | 0.32× |
| 8 | 16 | 336.288 | 134.782 | 2.50× |

For a single pair, direct indexed replay won at every size. At eight
factors, compiling the class took 3.15 times as long for one pair and
paid off for the 16-pair workload. These are correlated synthetic tests,
with some concurrent build and verification activity on the same Cloud
host. Do not infer a universal crossover. Generation of common inputs,
printing, the independent per-member equivalence pass, and proof checking
are outside both timing tables. The separate verified-algorithm pass on
all 98 edits took 69.95 seconds. Charging that audit to a single batch
would eliminate the observed acceleration. A proof of correspondence
between the indexed encoder and the abstract edge predicate would remove
the need for this separate computational cross-check.

The main process ran for 703.75 seconds. The resource wrapper reported
8,576 KiB peak RSS for both native benchmark processes. This is a process
measurement with a startup floor, unsuitable for comparing live cache
sizes. Full Rust enumeration took 2.57 seconds. The matched Rust slice
took 0.217 seconds including trace output, the independent Python procedure
1.905 seconds including checking the trace and Lean 9.27 seconds including
additional controls. The algorithms and duties differ. There is no controlled
evidence here that rewriting either orchestration tool in Rust would help.
Both projects were used as Python tools for the supervised local boundary.
Neither checkout had tracked Rust sources or Cargo manifests. No Hermes
executable was configured. No agent dispatch was needed.

## Assurance, related work and next experiment

[All six kernels](evidence/kernels.txt) accepted the 25 named roots with
only propext and Quot.sound. The [export digest](evidence/export.sha256)
was identical on a clean build. This assurance covers theorems in the
export and their dependencies. The native experiments, timing measurements,
automated review gates and Rust enumeration have separate evidence.

Related work already covers several ingredients.

* [Gécseg and Steinby, Tree Automata](https://arxiv.org/abs/1509.06233)
  gives background on tree languages and distinguishing contexts.
* [Fahrenberg and Legay, Featured Games](https://arxiv.org/abs/2005.05666)
  studies strategies across game variants. Here the public choice of repair
  precedes play under hidden interpretations.
* [Grädel, Lücking and Naaf, Semiring Provenance for Büchi Games](https://lmcs.episciences.org/13205/pdf)
  relates winning strategies, provenance and repair. Selden keeps occurrence
  identities in an external relation even when strategy behavior coincides.
* [Anand, Nayak and Schmuck, Synthesizing Permissive Winning Strategy Templates](https://arxiv.org/abs/2305.14026)
  studies representations of families of winning strategies. The observable
  here is a particular checker's full acceptance function in both polarities.

The defensible contribution is a proved characterization for Selden's
literal checker and a concrete family separating it from per-world
profiles. Priority across the broader literature remains open.

The next high-value test is on independently sourced histories. Freeze a
common public alphabet and observation map first. Group roots only after
checking each representative against its members at the required horizon.
Retain separators for groups that split at the next horizon. Report the
share of nonterminal winning profiles that merge, cold and repeated costs
against indexed replay, and whether the observed edits change the minimum
winning repair. The present family with 70 edits does not answer that last
question. A single consequential repair is demonstrated separately.
