# SeldenLean

Two readers agree the defense won five cases. They disagree about the facts. A new ruling for the plaintiff must work under both readings. **Which two cases would you set aside?**

[Try the five cases](https://seldenlean.tech/#workbench) · [Read the six proofs](https://seldenlean.tech/#capstone) · [Explore the Article 6 records](https://seldenlean.tech/#article-6) · [Reproduce the checks](#reproduce-the-checks)

SeldenLean formalizes a model of precedent in Lean 4. A filing supplies factors for two sides. A ruling chooses a side and cites a nonempty list of supporting factors. Its *width* is the length of that list. A common ruling must be legal in every reading of the record.

## One filing, three thresholds

Each column below is a past defense win. Each letter is a factor that distinguishes the new filing from that case in one reading. For example, K1 requires B under the first reading and C under the second. A common ruling must cite both while K1 stands.

| Reading | K1 | K2 | K3 | K4 | K5 |
| --- | --- | --- | --- | --- | --- |
| First | B | D | A | A | A |
| Second | C | E | A | A | A |

A case may be set aside only if the opposing side won in every reading. The same cases must go in both readings. All five are eligible here.

| Maximum cases set aside | One best choice | Factors still needed | Minimum width |
| ---: | --- | --- | ---: |
| 0 | None | A, B, C, D, E | 5 |
| 1 | K1 | A, D, E | 3 |
| 2 | K1 and K2 | A | 1 |

Set aside K1 and K3 instead and the ruling still needs three factors. Set aside K3 and K4 and it needs all five. The last column gives the minimum **over choices**. [Inspect the construction](PrecedentLean/RestorationSharp.lean#L7-L38) and the [sharp bound](PrecedentLean/RestorationSharp.lean#L168-L184).

For *q* readings and base width *k*, both positive, one family attains *k + q(m − d)* for every deletion budget *d* from zero to *m*. Here *q* = 2, *k* = 1 and *m* = 2. If the readings agree on the facts favoring the requested side at each case and an unedited ruling exists, restoring *m* cases to a ruling of width *k* [costs at most *m* additional factors](PrecedentLean/StructuralDichotomies.lean#L249-L275). Agreement on the winner and the reasons cited can still leave those facts in dispute.

## Three results to check

- **Can a score miss a good tradeoff?** In a [triangle](PrecedentLean/GraphRepair.lean#L309-L334) the three efficient pairs of width and deletion budget are (1, 3), (2, 2) and (3, 0). No positive integer weights on these costs select (2, 2), even allowing ties.
- **Can equally informative questions leave different options?** In [this construction](PrecedentLean/StructuralDichotomies.lean#L985-L1013) either first filing identifies the reading. Under the same width limit, every reply to one filing leaves a legal reply to the next query. Every reply to the other filing rules it out. The first reply enters the record.
- **Can there be zero conflicts and still be unavoidable errors?** Among 695 annotated European Court of Human Rights Article 6 records, a three-quarter vote cutoff leaves 133 with no factors. Of these, 71 carry one label and 62 the other. A rule using only the two retained factor sets must give these records the same answer. That explains 62 of the 67 minimum in-sample errors. The [conflict test](applications/article6.py#L44-L85) finds zero. It requires both records to contain factors of both signs. Empty records can never conflict under this test, yet they can force label errors. [Reproduce the data analysis](applications/README.md). These counts describe the sample and do not establish predictive accuracy on new cases.

<a id="start-here-six-statement-capstone"></a>

## Where the work lives

| Source | Scope |
| --- | --- |
| [Default library](PrecedentLean/ReleaseRoot.lean) | 49 modules. The comparator checks [157 named targets](comparator.json) with independently stated signatures. The [axiom check](PrecedentLeanTest/Portfolio.lean) confines their transitive dependencies to `propext` and `Quot.sound`. |
| [Standalone Capstone](https://github.com/vinicius-pi/PrecedentLean-Capstone/tree/31aba54) | Six constructions with their own specification and Linux verification receipt. The library proves the [equivalence](PrecedentLean/ReasonModel.lean#L43) between the pairwise conflict test and inconsistency in Horty’s priority order. |
| [Optional Blueprint](Blueprint/inventory.json) | 105 historical entries across a graph with 19 extra modules, including ten benchmark modules. Of these entries, 42 depend on `Classical.choice`. The default build and comparator omit the extra modules. |

The axiom guarantee follows the list of targets. Other declarations in the default modules, including `PrecedentLean.required_iff_empty_differences` and `PrecedentLean.ProceduralBounds.BK19a_ordinary`, use `Classical.choice`.

## Reproduce the checks

Use the [pinned Lean toolchain](lean-toolchain) and Python 3.11 or later. Run these commands from the repository root. The final command requires Linux with a working bubblewrap sandbox.

```sh
lake build
lake test
python scripts/compare_statements.py
```

The comparator elaborates the independent signatures in a temporary challenge tree, exports both declaration closures and compares them. Import the default library with `import PrecedentLean`.

### Reference catalogue

To render the optional [reference catalogue](Blueprint/inventory.json), run `python scripts/build_blueprint.py --output site/SeldenLean` and open `site/SeldenLean/index.html`.

## Background and citation

The model draws on John F. Horty and Trevor J. M. Bench-Capon’s [A factor-based definition of precedential constraint](https://link.springer.com/article/10.1007/s10506-012-9125-8). The [research notes](docs/research-notes.md) give the assumptions behind the constructions and the limits of the formalization.

Vinícius M. Pimenta directs the project. [Authorship and tools](docs/research-notes.md#L50)

[Cite the software](CITATION.cff) · [Apache 2.0](LICENSE) · [Contact](https://seldenlean.tech/#contact)
