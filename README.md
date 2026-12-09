# SeldenLean

Two readings of the same precedent can support its outcome for different reasons. Suppose the record admits both readings and the next ruling must stand under either one. The least number of cited reasons measures the cost of deciding under that ambiguity. The question changes again if the same historical decision can be set aside under both readings, or if asking a test question adds a new precedent to the record.

SeldenLean studies these questions in a finite model of precedent derived from John Horty’s work. A filing supplies factors for two sides. A ruling selects one side and cites a nonempty list of supporting factors. Its **width** is the length of that list. A ruling is common to a family of readings when the very same ruling is legal in each one.

## One filing, three thresholds

Consider two readings, a base width of one, and a budget of at most two shared deletions. The sharp restoration theorem constructs a single family of histories and a single filing for which the following minima hold simultaneously.

| Maximum shared deletions | Least width of a common plaintiff ruling |
|---:|---:|
| 0 | 5 |
| 1 | 3 |
| 2 | 1 |

The middle row makes two claims. With a budget of one, there is a choice of deletion and a three-citation ruling that works under both readings. Every plaintiff ruling of width at most two fails, whichever eligible deletion is chosen. The filing and the histories stay fixed as the budget changes. A deletion removes the same record key across readings, and the key must have an adverse outcome in every reading.

For positive reading count *q* and base width *k*, the construction realizes the minimum *k + q(m − d)* for each budget *d* from zero to *m*. Other families can require fewer citations. The [research notes](docs/research-notes.md) give the hypotheses behind the general upper bound, the deletion counterexample and the strategic probe example, and the scope of the empirical results.

## Where the work lives

The Lean library is named `PrecedentLean`. The research root collects the 157 compared statements. The test library holds the separate statement specifications and finite examples that exercise their hypotheses. The Article 6 application starts from the upstream annotations. [Research notes](docs/research-notes.md) · [Article 6 reproduction](applications/README.md)

## Reference catalogue

The optional Blueprint traces 105 declarations through the compiled library. Its two indexes distinguish the historical catalogue, including 42 declarations that use `Classical.choice`, from the 157 compared statements. Generate both pages with `python scripts/build_blueprint.py --output site/SeldenLean` and open `site/SeldenLean/index.html`. The default build omits the benchmark tables and the renderer.

## Reproduce the checks

From the repository root with Python 3.11 or later and the Lean toolchain in `lean-toolchain` on PATH:

```sh
lake build
lake test
python scripts/compare_statements.py
```

The last command requires Linux with working bubblewrap. It elaborates the independently stated signatures in a temporary challenge tree, exports both declaration closures, and invokes the paranoid comparator. The permanent solution and test sources contain the proofs. The targets collectively use the axioms `propext` and `Quot.sound`. A downstream Lean file can import the library with `import PrecedentLean`.

The six-statement [PrecedentLean-Capstone](https://github.com/vinicius-pi/PrecedentLean-Capstone) has its own frozen source and receipt. A flagship Linux verification receipt identifies the exact source commit and tree, exports and checker modes to which it applies. Vinícius M. Pimenta directs the project, with AI assistance in formalization, testing, and documentation.
