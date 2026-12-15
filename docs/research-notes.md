# Results and evidence

## Common rulings and repair

In Horty’s reason model (`PrecedentLean/ReasonModel.lean`), a precedent induces priority relations `CaseOrder` and `BaseOrder` over reasons, and a docket is `Consistent` when `BaseOrder` contains no opposite priority cycle (`¬ Inconsistent Γ`). By `PrecedentLean.inconsistent_iff_pairwise_conflict`, that quantified `BaseOrder` consistency condition is logically equivalent to the decidable absence of pairwise conflicts: two opposite-outcome rulings whose cited reasons each occur among the other case’s facts. The standalone six-statement [`vinicius-pi/PrecedentLean-Capstone`](https://github.com/vinicius-pi/PrecedentLean-Capstone) (frozen parentless commit `31aba54`) takes pairwise non-conflict directly as its definition of `Consistent`; `PrecedentLean.inconsistent_iff_pairwise_conflict` supplies the exact formal bridge back to Horty’s `BaseOrder` semantics.

Across a multi-reading family, the *q*-fold blowup in common ruling width arises from **record/fact uncertainty across readings** rather than ratio ambiguity. In the sharp constructions (`PrecedentLean.UniformDeletion` and `PrecedentLean.SharedRepair.Restoration.Sharp`), every reading assigns an aligned historical decision the same adverse outcome and the same singleton ratio, while disagreeing on which pro-side facts that historical record established, and therefore on which distinguishing factors remain open to the next court. Conversely, when all readings agree extensionally on pro-side historical facts at each aligned key (`SharedProFacts`), `shared_pro_facts_collapse` (`PrecedentLean.StructuralDichotomies.shared_restore`) collapses the restoration upper bound from *k + qm* to *k + m*, independent of the reading count *q*. The only instance in this repository (`PrecedentLeanTest/JointApplications.lean`) applies `shared_restore` to a family whose readings coincide and takes the width-*(k + m)* conclusion as its finiteness premise. A witness with distinct readings is open.

In the constructed chronological histories, each earlier case was legally decided at width one when it arrived. A reading can thus be individually decidable at width one while a single ruling valid across every reading requires many more citations. Together with the two counterexamples in the next section, the six Capstone results are best understood as **six verified sharp constructions** on finite, chronologically realizable dockets rather than deep asymptotic complexity theorems.

| Capstone declaration | Verified sharp construction / bound |
|---|---|
| `uniform_deletion_discontinuity` | For every positive *n*, *n* chronologically built width-one readings share the same adverse outcome and singleton ratio at one aligned key while omitting different plaintiff facts (`PrecedentLean.UniformDeletion`). The common plaintiff-side minimum width is *n* with the key retained and 1 after that single key is deleted across all readings. |
| `shared_restoration_upper_bound` | Start with a common ruling of width at most *k* legal after at most *m* eligible shared deletions. An unedited common ruling of finite width exists iff every active adverse gap is nonempty; appending one distinguishing citation per `(reading, deleted key)` residual gap then restores legality within width *k + qm* across *q* readings (`PrecedentLean.SharedRepair.Restoration.restore_width`). |
| `shared_restoration_sharp_frontier` | One chronologically realizable family and one filing simultaneously attain the exact plaintiff-side minimum *k + q(m − d)* at every shared deletion budget *d ≤ m* for positive *q* and *k* (`PrecedentLean.SharedRepair.Restoration.Sharp.frontier`). |
| `shared_pro_facts_collapse` | When all readings agree on the facts favoring the chosen side at each aligned key (`SharedProFacts`), any edited common ruling within budgets *k, m* together with finite-width unedited feasibility yields an unedited common ruling within width *k + m*, removing the factor *q* (`PrecedentLean.StructuralDichotomies.shared_restore`). |

## Two failures of local reasoning

The remaining two Capstone constructions isolate finite obstructions to greedy citation selection and eager epistemic probing. Neither declaration name exists in this repository. Both are in `PrecedentLean-Capstone@31aba54`, whose proofs this repository does not re-verify. `Probe.partition_inversion`, `Probe.identifying_loses` and `Probe.domino_two_rounds` state the parts of the probe inversion here. The greedy counterexample is not stated here. `StructuralDichotomies.mandatory_iff` gives the general condition it instantiates: a ruling's missed keys are eligible for deletion iff the ruling hits the gap of every undeletable key.

In `undeletable_key_obstructs_greedy`, one factor appears in the singleton adverse gaps at two keys, another at just one. Choosing the more frequent factor leaves an ineligible key uncovered, so increasing the deletion budget cannot save that choice. Choosing the other factor gives a width-one ruling after two eligible deletions. This counterexample addresses selection by gap frequency.

In `probe_information_commitment_inversion`, every legal width-one response to the identifying filing reveals the reading. That same response enters the docket. From the resulting position no subsequent width, finite horizon, or pool of filings guarantees plaintiff capture. A different first filing leaves both readings possible after every legal width-one response and guarantees capture within one further round. The strategic comparison depends on the obligation to handle every legal response.

## What the empirical counts measure

The recorded Article 6 sensitivity sweep applies 32 cutoffs to the same 695 labeled rows. Each cutoff produced zero conflicts under the specified encoding. A second calculation groups rows with identical signed factor masks. Within each group, a deterministic classifier that sees only that mask must assign one label. Its smallest possible number of errors on these rows is the sum of the minority-label counts.

| Cutoff | Minimum errors using the signed mask alone |
|---:|---:|
| 0 | 3 |
| 1/2 | 10 |
| 3/4 | 67 |
| 1 | 70 |

Across the aligned readings at 1/2, 3/4, and 1, 532 record IDs have a legal nonempty winning ratio in all three, 25 in two, 116 in one, and 22 in none. Those counts exhaust the 695 IDs. In the separate S3 census, 118 of 153 pair masks were eligible and 35 were excluded. Five evaluated triples belong to a separate enumeration.

These calculations describe the encoding and its coverage. Identifying what a court treated as authoritative, including the relationship between Chamber and Grand Chamber decisions, requires legal interpretation of the underlying judgments. The signed-mask sweep can be reproduced from the four pinned upstream blobs. Independent legal-semantic review remains open. [Reproduce the cutoff sweep](../applications/README.md)

## Sources and scope

The legal vocabulary draws on John Horty’s *Rules and Reasons in the Theory of Precedent* (2011) and *The Logic of Precedent* (2025). The model uses two sides, flat factors and nonempty reasons. Shared deletion requires distinct, aligned record keys and a single edit across readings. The histories in the sharp constructions carry additional chronology and consistency assumptions. Interpreting judicial hierarchy, procedural authority, and a contested ratio requires evidence outside those definitions.

The default library `PrecedentLean` has 49 modules. The import closure of `PrecedentLean.ReleaseRoot` has 48. The comparator list names 157 target theorems whose transitive axioms are confined to `{propext, Quot.sound}`. The list includes closed finite checks as well as parametric theorems. Other declarations in the same modules use `Classical.choice`, including `PrecedentLean.required_iff_empty_differences` and `PrecedentLean.ProceduralBounds.BK19a_ordinary`. The solution, independently stated propositions, and joint witness tests have separate import roots.

- **Optional Blueprint and benchmarks (`Blueprint`)**: the non-default `Blueprint` library in `lakefile.toml` (`Blueprint.Inventory`) imports 19 additional `PrecedentLean.*` modules. Nine are historical or extension modules (`DHRM`, `DSL`, `FastBitBase`, `FeasibleExtrema`, `Hierarchy`, `Intermediate`, `Projection`, `Reinterpretation`, `WildAnimals`). Ten are benchmark modules under `PrecedentLean/Benchmarks/`. The library renders a historical catalogue of 105 declarations, 42 of which depend on `Classical.choice`. Default `lake build` and the comparator omit these 19 modules.
- **Standalone Capstone (`PrecedentLean-Capstone`)**: frozen parentless commit `31aba54` packages the six sharp constructions as a separate verification object whose pairwise `Consistent` predicate aligns with `BaseOrder` consistency via `PrecedentLean.inconsistent_iff_pairwise_conflict`.

Author-directed AI assistance covered transcription, proof and test development, and documentation. The first-party code is licensed under Apache-2.0. Dataset terms appear with their input manifest. [Software citation](../CITATION.cff)

## Assurance and interpretation

Five checks answer different questions. Lean elaborates the definitions and proofs. The statement comparison checks 157 named types in `PrecedentLean.ReleaseRoot` against independently written propositions. The axiom restriction follows target membership even when a module supplies declarations to both indexes. Dependency inspection in `PrecedentLeanTest/Portfolio.lean` gates each of those 157 targets’ transitive axioms to `{propext, Quot.sound}` (while `scripts/build_blueprint.py` separately audits the optional `Blueprint` catalogue, recording its 42 `Classical.choice` declarations). Concrete joint witnesses exercise hypotheses on the same inputs. Empirical replay checks calculations against pinned observations and certificates. Neither machine checking nor agreement with the confidential development supplies independent human mathematical or legal review.

Canavotto’s Observation 5.5 concerns the static characterization used as background. The dynamic court and its defense invariant add explicit transition assumptions. A symbol-by-symbol fidelity review against the paper and its correction remains open. The executable FastBitBase representation (in the optional `Blueprint` closure) assigns factor indices strictly below 64. The abstract list model carries no such index bound. SlotMIL and null adjudication remain future work. [Canavotto](https://doi.org/10.1007/s10506-023-09382-7) · [Correction](https://doi.org/10.1007/s10506-024-09392-z)
