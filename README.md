# SeldenLean

Two readings of the same precedent can agree on its outcome and stated ratio while disagreeing on which pro-side facts the historical record established. Suppose the record admits several such readings and the next ruling must stand under every one. In this model, the *q*-fold blowup in common ruling width comes from **record/fact uncertainty across readings** (`PrecedentLean.UniformDeletion`), not from ratio ambiguity ("supporting its outcome for different reasons"): when readings agree on which pro-side facts each aligned precedent contained, `shared_pro_facts_collapse` (`PrecedentLean.StructuralDichotomies.shared_restore`) collapses the restoration bound from *k + qm* to *k + m*, independent of the reading count *q*. The tradeoff shifts again when one shared historical deletion must apply across all readings, or when asking a test question appends the court's reply to the docket as binding precedent.

SeldenLean studies these finite constructions in a model of precedent derived from John Horty’s work. A filing supplies factors for two sides. A ruling selects one side and cites a nonempty list of supporting factors. Its **width** is the length of that list. A ruling is common to a family of readings when the very same ruling is legal in each one.

## Start here: six-statement Capstone

For a self-contained entry point, start with [`vinicius-pi/PrecedentLean-Capstone`](https://github.com/vinicius-pi/PrecedentLean-Capstone) (frozen parentless commit `31aba54`). Rather than claiming deep asymptotic complexity theorems, Capstone isolates **six verified sharp constructions** on chronologically realizable dockets: a single-deletion width-*n* discontinuity, the *k + qm* restoration upper bound, a matching *k + q(m − d)* sharp frontier, the *k + m* collapse under shared pro-side facts, an eligibility counterexample to greedy gap-frequency selection, and a two-round probe information/commitment inversion.

Capstone defines docket `Consistent` directly by pairwise non-conflict between opposite-outcome cases so its standalone specification stays compact. In this library, that pairwise predicate is proved logically equivalent to Horty’s quantified `BaseOrder` priority-order consistency via `PrecedentLean.inconsistent_iff_pairwise_conflict` (in `PrecedentLean/ReasonModel.lean`).

## One filing, three thresholds

Consider two readings, a base width of one, and a budget of at most two shared deletions. The sharp restoration theorem constructs a single family of histories and a single filing for which the following minima hold simultaneously.

| Maximum shared deletions | Least width of a common plaintiff ruling |
|---:|---:|
| 0 | 5 |
| 1 | 3 |
| 2 | 1 |

The middle row makes two claims. With a budget of one, there is a choice of deletion and a three-citation ruling that works under both readings. Every plaintiff ruling of width at most two fails, whichever eligible deletion is chosen. The filing and the histories stay fixed as the budget changes. A deletion removes the same record key across readings, and the key must have an adverse outcome in every reading.

For positive reading count *q* and base width *k*, the construction realizes the minimum *k + q(m − d)* for each budget *d* from zero to *m*. Other families can require fewer citations—in particular, *k + m* whenever pro-side historical facts are shared across readings. The [research notes](docs/research-notes.md) give the hypotheses behind the general upper bound, the shared-fact collapse, the deletion and probe counterexamples, and the scope of the empirical results.

## Where the work lives

The default library (`PrecedentLean` / `PrecedentLean.ReleaseRoot`, 49 modules) contains a verified portfolio of 157 target theorems whose transitive axioms are confined to `{propext, Quot.sound}`. Other declarations in the same modules use `Classical.choice`, including `PrecedentLean.required_iff_empty_differences` and `PrecedentLean.ProceduralBounds.BK19a_ordinary`. The full list is in `comparator.json`. The transitive axiom check is in `PrecedentLeanTest/Portfolio.lean`.

- **Optional historical Blueprint & Benchmarks (`Blueprint`)**: declared as a non-default library in `lakefile.toml`, `Blueprint.Inventory` imports 19 additional `PrecedentLean.*` modules (9 historical/extension modules and 10 benchmark modules under `PrecedentLean/Benchmarks/`), including 42 historical declarations that use `Classical.choice`. None of these 19 extra modules are built by default `lake build` or included in the 157-target comparator gate.
- **Empirical replay (`applications/`)**: reproduces the ECtHR Article 6 cutoff and signed-mask sweep from pinned upstream annotations. [Research notes](docs/research-notes.md) · [Article 6 reproduction](applications/README.md)

## Optional research

[Selden I](research/README.md) proves when a strategy can be reused after record edits.
[Selden II](research/II/README.md) decides whether two histories admit the same
certificates at a fixed horizon and produces a witness when they differ.
Both experiments live outside the default build and the 157-target comparator.
See the [review guide](docs/selden-campaigns.md) for checks and archive provenance.

## Reference catalogue

The optional `Blueprint` library traces 105 declarations across the extended module graph (19 modules beyond `PrecedentLean.ReleaseRoot`, including the 10 `PrecedentLean/Benchmarks/*` modules). Its two rendered indexes explicitly segregate that historical catalogue—including the 42 declarations that depend on `Classical.choice`—from the 157-target `ReleaseRoot` portfolio gated to `{propext, Quot.sound}`. Build the optional target and generate both pages with `python scripts/build_blueprint.py --output site/SeldenLean`, then open `site/SeldenLean/index.html`. Default `lake build` and `compare_statements.py` omit `Blueprint`, the 10 benchmark modules, and the HTML renderer.

## Reproduce the checks

From the repository root with Python 3.11 or later and the Lean toolchain in `lean-toolchain` on PATH:

```sh
lake build
lake test
python scripts/compare_statements.py
```

The last command requires Linux with working bubblewrap. It elaborates the independently stated signatures in a temporary challenge tree, exports both declaration closures, and invokes the paranoid comparator. The permanent solution and test sources contain the proofs. All 157 compared targets in `PrecedentLean.ReleaseRoot` collectively use only the axioms `propext` and `Quot.sound`. A downstream Lean file can import the default library with `import PrecedentLean`.

The standalone six-statement [`PrecedentLean-Capstone`](https://github.com/vinicius-pi/PrecedentLean-Capstone) (`31aba54`) carries its own frozen source and Linux verification receipt; flagship receipts identify the exact source commit and tree, exports, and checker modes to which they apply. Vinícius M. Pimenta directs the project, with AI assistance in formalization, testing, and documentation.
