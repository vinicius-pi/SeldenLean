# SeldenLean

SeldenLean formalizes a two-sided factor model of precedent in Lean 4. Its results are hitting-set constructions and finite certificates on purpose-built dockets. They show what the model forces on those dockets. They do not state a general law of legal reasoning.

[Try the five cases](https://seldenlean.tech/#workbench) · [Explore the Article 6 records](https://seldenlean.tech/#article-6) · [Reproduce the checks](#reproduce-the-checks)

A filing supplies factors for two sides. A ruling chooses a side and cites a nonempty list of supporting factors. Its *width* is the length of that list. A reading is one account of which facts the historical record established. A common ruling must be legal under every reading.

## Core results

### 1. Sharp restoration frontier

[`SharedRepair.Restoration.Sharp.frontier`](PrecedentLean/RestorationSharp.lean#L168-L184) is a parametric Lean theorem. Fix *q* > 0 readings, base width *k* > 0 and *m* ≥ 0. For every deletion budget *d* ≤ *m*, one constructed family and one filing satisfy: a common plaintiff ruling of width *b* exists after *d* shared deletions iff *k* + *q*(*m* − *d*) ≤ *b*. Each of the first *m* deletions saves exactly *q* citations. The family is built for the theorem and the counting is elementary.

The instance *q* = 2, *k* = 1, *m* = 2 has five past defense wins. Each letter is a factor that distinguishes the new filing from that case under one reading. K1 requires B under the first reading and C under the second, so a common ruling must cite both while K1 stands.

| Reading | K1 | K2 | K3 | K4 | K5 |
| --- | --- | --- | --- | --- | --- |
| First | B | D | A | A | A |
| Second | C | E | A | A | A |

A case may be set aside only if the opposing side won it under every reading. The same cases are set aside under both readings. All five are eligible here.

| Maximum cases set aside | Lean witness | Factors still needed | Minimum width |
| ---: | --- | --- | ---: |
| 0 | None | A, B, C, D, E | 5 |
| 1 | K2 | A, B, C | 3 |
| 2 | K1 and K2 | A | 1 |

The witness column is the edit built by [`edit_upper`](PrecedentLean/RestorationSharp.lean#L96-L97). The last column is the minimum over every choice of cases, which `frontier` proves. Setting aside K1 instead of K2 also reaches width 3. Setting aside K3 and K4 leaves all five factors. Lean does not check these two alternatives. [Inspect the construction](PrecedentLean/RestorationSharp.lean#L7-L38).

### 2. Matched probes, opposite commitments

[`StructuralDichotomies.Probe.Matched.matched_commitments`](PrecedentLean/StructuralDichotomies.lean#L985-L1003) is parametric in *n* over one fixed docket gadget. Two first filings admit a bijection between their legal replies that preserves which readings survive. Either filing identifies the reading ([`matching_identifies`](PrecedentLean/StructuralDichotomies.lean#L1005-L1013)). Under width limit *n* + 1, every legal reply to the first filing leaves a legal reply to the next query. Every legal reply to the second rules it out. The reply enters the record, so the two filings carry the same information and leave different options. The separation holds by construction.

### 3. Article 6: zero conflicts, forced errors

Among 695 annotated European Court of Human Rights Article 6 records, a three-quarter vote cutoff leaves 133 records with no retained factors. Of these, 71 carry one label and 62 the other. A rule that uses only the retained factor sets must give these 133 records the same answer. That accounts for 62 of the 67 minimum in-sample errors at this cutoff. The [conflict test](applications/article6.py#L44-L85) reports zero conflicts, because it requires factors of both signs in both records. These counts come from a Python replay of pinned upstream data, not from Lean. They describe this sample and do not measure accuracy on new cases. [Reproduce the analysis](applications/README.md)

## Three tiers

### (a) Parametric Lean theorems

- `Sharp.frontier` and `Probe.Matched.matched_commitments`, above.
- [`Restoration.restore_width`](PrecedentLean/SharedRestoration.lean#L136-L140): if every active gap is nonempty, an edited common ruling within width *k* and budget *m* becomes an unedited common ruling within width *k* + *qm*, one extra citation per (reading, deleted key).
- [`Restoration.restoration_iff`](PrecedentLean/SharedRestoration.lean#L158-L162): once some edit is feasible, an unedited common ruling exists iff every active gap is nonempty.
- [`UniformDeletion.exact_common_width`](PrecedentLean/UniformDeletion.lean#L133-L136): *n* readings that differ at one shared key need common width *n*, and width 1 after that key is deleted.
- [`StructuralDichotomies.shared_restore`](PrecedentLean/StructuralDichotomies.lean#L249-L275): if the readings agree on the requested side's facts at each key and some unedited common ruling exists, restoring *m* deleted keys costs at most *m* citations, independent of *q*. Readings can agree on the winner and the cited reasons and still disagree on these facts. The only instance in this repository uses identical readings and takes the conclusion as its finiteness premise. A witness with distinct readings is open.
- [`inconsistent_iff_pairwise_conflict`](PrecedentLean/ReasonModel.lean#L38-L49): bridge lemma between inconsistency in Horty's priority order and the pairwise conflict test.

### (b) Finite witnesses

Statements about one fixed docket, graph or set of cases.

- [`Probe.partition_inversion`](PrecedentLean/StructuralDichotomies.lean#L796) and [`Probe.domino_two_rounds`](PrecedentLean/StructuralDichotomies.lean#L806), by `decide`: one first filing identifies the reading. The other leaves both readings possible and wins within two rounds at width one.
- [`Probe.identifying_loses`](PrecedentLean/StructuralDichotomies.lean#L837): on the same docket, after a width-one reply to the identifying filing, no width, horizon or pool of filings guarantees a plaintiff win.
- [`Graph.triangle_frontier`](PrecedentLean/GraphRepair.lean#L309-L330), by case analysis: on one triangle the minimal (width, deletion budget) pairs are (1, 3), (2, 2) and (3, 0). [`Graph.unsupported_middle`](PrecedentLean/GraphRepair.lean#L332-L336), by `omega`, is the inequality showing that no weights *a* ≥ 0, *b* > 0 make (2, 2) minimize *a*·width + *b*·deletions. Lean does not connect the two statements. This is the standard unsupported efficient point of weighted-sum scalarization.
- [`EmpiricalSpectrum.mask65600_orbits`](PrecedentLean/EmpiricalSpectrum.lean#L58) and [`mask131075_orbits`](PrecedentLean/EmpiricalSpectrum.lean#L68), by `decide +kernel`: two- and three-slot assignments for the observed relations among two sets of six Article 6 cases. `mask65600_minimum` and `mask131075_minimum` prove that no smaller assignment exists.

### (c) Empirical replay

- [`applications/`](applications/README.md): the Article 6 cutoff sweep and signed-mask minimum errors. The script authenticates four pinned upstream blobs and three bundled inputs before calculating.

## Scope of the checks

- `lake build` builds the default library `PrecedentLean`.
- `lake test` runs `PrecedentLeanTest`. [`Portfolio.lean`](PrecedentLeanTest/Portfolio.lean) requires the transitive axioms of every target in [`comparator.json`](comparator.json) to lie in {`propext`, `Quot.sound`}. Other declarations, including `required_iff_empty_differences` and `ProceduralBounds.BK19a_ordinary`, use `Classical.choice`.
- `scripts/compare_statements.py` compares every target with an independently stated signature. The target list includes closed finite checks as well as parametric theorems.
- The optional `Blueprint` library catalogues historical declarations from 19 extra modules, some of which use `Classical.choice`. The default build, the axiom check and the comparator omit it.

## Reproduce the checks

Use the [pinned Lean toolchain](lean-toolchain) and Python 3.11 or later. Run these commands from the repository root. The comparator requires Linux with a working bubblewrap sandbox.

```sh
lake build
lake test
python scripts/compare_statements.py
```

The comparator elaborates the independent signatures in a temporary challenge tree, exports both declaration closures and compares them. Import the library with `import PrecedentLean`. To render the optional catalogue, run `python scripts/build_blueprint.py --output site/SeldenLean` and open `site/SeldenLean/index.html`.

<a id="start-here-six-statement-capstone"></a>

## Related repository

[`PrecedentLean-Capstone@31aba54`](https://github.com/vinicius-pi/PrecedentLean-Capstone/tree/31aba54) is a separate, frozen repository with six constructions and its own Linux verification receipt. This repository does not re-verify it. Five of the six have counterparts here, listed in the [research notes](docs/research-notes.md). The greedy-selection counterexample is not stated here. [`StructuralDichotomies.mandatory_iff`](PrecedentLean/StructuralDichotomies.lean#L135-L138) states the general condition it instantiates: a ruling's missed keys are eligible for deletion iff the ruling hits the gap of every undeletable key.

## Background and citation

The model draws on John F. Horty and Trevor J. M. Bench-Capon's [A factor-based definition of precedential constraint](https://link.springer.com/article/10.1007/s10506-012-9125-8). The [research notes](docs/research-notes.md) give the assumptions behind each construction and the limits of the formalization.

Vinícius M. Pimenta directs the project. Author-directed AI assistance covered transcription, proof and test development, and documentation.

[Cite the software](CITATION.cff) · [Apache 2.0](LICENSE) · [Contact](https://seldenlean.tech/#contact)
