# Results and evidence

## Common rulings and repair

The model treats two opposite rulings as conflicting when each ruling’s cited reasons occur among the other filing’s factors on the relevant side. A reply must preserve the consistency of the docket. In the constructed chronological histories, each earlier case was legally decided at width one when it arrived. A reading can thus be individually easy to decide while a ruling valid under every reading needs many more reasons.

| Capstone declaration | What the statement establishes |
|---|---|
| `uniform_deletion_discontinuity` | For every positive *n*, the construction has *n* readings, each admitting a width-one ruling. The common plaintiff-side minimum is *n* with the key retained and one after the same key is removed everywhere. |
| `shared_restoration_upper_bound` | Start with a particular ruling legal after at most *m* eligible deletions, at width at most *k*. An unedited common ruling of finite width exists exactly when every active adverse gap is nonempty. In that case, appending citations to the original reasons suffices within width *k + qm* for *q* readings. |
| `shared_restoration_sharp_frontier` | One family and one filing attain the exact plaintiff-side minimum *k + q(m − d)* at every deletion budget *d ≤ m* for positive *q* and *k*. |
| `shared_pro_facts_collapse` | If all readings agree on the facts favoring the chosen side at each aligned key, an edited common ruling within the budgets *k, m* and the existence of some finite-width unedited common ruling imply an unedited common ruling within width *k + m*. |

## Two failures of local reasoning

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

The library preserves the research development’s Lean namespaces. The solution, independently stated propositions, and witness tests have separate import roots. The comparator checks a portfolio of 157 named statements. The six-result Capstone is a separate verification object. Author-directed AI assistance covered transcription, proof and test development, and documentation. The first-party code is licensed under Apache-2.0. Dataset terms appear with their input manifest. [Software citation](../CITATION.cff)

## Assurance and interpretation

Five checks answer different questions. Lean elaborates the definitions and proofs. The statement comparison checks 157 named types against independently written propositions. Dependency inspection records each proof’s transitive axioms. Concrete joint witnesses exercise hypotheses on the same inputs. Empirical replay checks calculations against pinned observations and certificates. Neither machine checking nor agreement with the confidential development supplies independent human mathematical or legal review.

Canavotto’s Observation 5.5 concerns the static characterization used as background. The dynamic court and its defense invariant add explicit transition assumptions. A symbol-by-symbol fidelity review against the paper and its correction remains open. The executable FastBitBase representation assigns factor indices strictly below 64. The abstract list model carries no such index bound. SlotMIL and null adjudication remain future work. [Canavotto](https://doi.org/10.1007/s10506-023-09382-7) · [Correction](https://doi.org/10.1007/s10506-024-09392-z)
