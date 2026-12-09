# SeldenLean

Two courts can reach the same outcome for different reasons. Suppose the record admits both readings and the next ruling must stand under either one. How many reasons must the court give? The question changes again if the same historical decision can be set aside under both readings, or if asking a test question adds a new precedent to the record.

SeldenLean studies these questions in a finite model of precedent derived from John Horty’s work. A filing supplies factors for two sides. A ruling selects one side and cites a nonempty list of supporting factors. Its **width** is the length of that list. A ruling is common to a family of readings when the very same ruling is legal in each one.

## One filing, three thresholds

Consider two readings, a base width of one, and a budget of at most two shared deletions. The sharp restoration theorem constructs a single family of histories and a single filing for which the following minima hold simultaneously.

| Maximum shared deletions | Least width of a common plaintiff ruling |
|---:|---:|
| 0 | 5 |
| 1 | 3 |
| 2 | 1 |

The middle row makes two claims. With a budget of one, there is a choice of deletion and a three-citation ruling that works under both readings. Every plaintiff ruling of width at most two fails, whichever eligible deletion is chosen. The filing and the histories stay fixed as the budget changes. A deletion removes the same record key across readings, and the key must have an adverse outcome in every reading.

For positive reading count *q* and base width *k*, the construction realizes the minimum *k + q(m − d)* for each budget *d* from zero to *m*. Other families can require fewer citations. The [research notes](docs/research-notes.md) give the hypotheses behind the general upper bound, the two strategic counterexamples, and the scope of the empirical results.

## Where the work lives

SeldenLean is the research home for the Lean library, its applications, and the Blueprint that connects mathematical exposition to declarations. The library retains the name `PrecedentLean`. This checkout begins with the research guide. The public library, datasets, and Blueprint are still in preparation.

The companion [PrecedentLean-Capstone](https://github.com/vinicius-pi/PrecedentLean-Capstone) fixes six statements and their proofs for independent comparison. Its source candidate has passed local checks. Hosted review and registration are pending. The work is directed by Vinícius M. Pimenta, with AI assistance in formalization, testing, and documentation.
