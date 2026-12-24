# SeldenLean

> For Law we have a measure, know what to trust to.
>
> John Selden, *Table Talk*

An old case went to the defendant. Two lawyers read the judgment. One says the plaintiff in that case had given notice but had no receipt. The other says she had a receipt but never gave notice. Now the same defense is raised against you, and you have both.

If you knew which lawyer was right, you could get past the old case with one fact, the one that plaintiff did not have. You don't know, so an opinion in your favor has to cite both. That is the price of one doubt about one old case.

SeldenLean works out how high this price can go, what brings it down, and when asking a court to settle the doubt makes things worse. Everything is proved in Lean 4, in about 1,300 lines that depend on nothing but Lean.

## Results

**There is no ceiling.** One old case that can be read in *n* ways can force an opinion to cite *n* facts, where a single fact would do if the right reading were known. ([`one_case`](Selden/Price.lean))

**Setting cases aside has an exact exchange rate.** Setting aside an old case that could be answered saves at most one citation per reading. Some records reach that limit at every step. This one has five old cases and two readings:

| Cases set aside | Facts the opinion must cite |
| :---: | :---: |
| 0 | 5 |
| 1 | 3 |
| 2 | 1 |

It matters which cases go. Set aside the wrong two and the opinion still needs five facts. ([`Record.restore`](Selden/SetAside.lean), [`price_list`](Selden/Price.lean), [`loadBearing_iff`](Selden/Gap.lean))

**What readers disagree about matters more than how many there are.** Suppose they agree on what the losing side had in each old case, and argue about anything else, such as why it lost. Then putting a case back never costs more than one citation, with two readings or with two thousand. ([`Record.restore_of_agree`](Selden/SetAside.lean))

**Asking first can lose you the case.** You could bring a small test case, to see which reading the court follows. There is a record with two test cases to choose from. A court that gives one reason at a time has to answer both the same way, for the same reason, and the reason tells you which reading is right. After the first test you can still win your own dispute. After the second you cannot, whatever you cite. The second test included your own facts, and its answer is now a precedent. ([`two_tests`](Selden/TestCase.lean), [`lost_test_binds`](Selden/TestCase.lean))

## Do readers really disagree?

Yes. For a [study published in 2023](https://doi.org/10.1145/3594536.3595158), 27 people annotated judgments of the European Court of Human Rights on the right to a fair trial. All 27 read the same eight judgments. On none of the eight did everyone record the same facts, and one judgment came back in 18 different versions.

What would that have cost? In this dataset, hardly ever an extra citation. For 372 of the 375 judgments read by more than one person, any new dispute that can get past the judgment on every reading can do it with one citation. For the other three the most is two. The third result above says why. These readers disagreed mostly about what the *winner* had, and that is free. The price depends on what the *loser* had, and hardly anyone wrote that down: 133 facts, against 2,347 for the winner, and none at all in the judgments the State won.

It can also cost the whole case. In 44 of the 375 the readers disagree about what the loser had. For each of those there is a new dispute that gets past the judgment on one person's reading and cannot on another's, whatever it cites.

So this data shows that readers disagree, and it cannot show how often that costs something. Anyone building a dataset of precedents should record the losing side's facts. The table and a short script are in [`data/`](data/README.md).

## Check it

```sh
lake build                    # a few seconds
lake test                     # no sorry, no axiom of choice
lake exe selden               # the numbers in the table
lake comparator --paranoid    # Lean's own referee
python3 data/article6.py      # the 27 readers
```

You do not have to read the proofs to trust the results. Read the definitions in [`Selden/Basic.lean`](Selden/Basic.lean) and the statements in [`Challenge.lean`](Challenge.lean), about 220 lines in all. The comparator confirms that the library proves exactly those statements and has six different proof checkers go over the proofs. It runs on Linux and needs [bubblewrap](https://github.com/containers/bubblewrap). It looks only at the names in [`comparator.json`](comparator.json), and `lake test` fails if a statement on the page is not one of them.

| File | What is in it |
| --- | --- |
| [`Selden/Basic.lean`](Selden/Basic.lean) | Every definition |
| [`Challenge.lean`](Challenge.lean) | Every main result, on one page, without proofs |
| [`Selden/Gap.lean`](Selden/Gap.lean) | What a reason has to do, and which old cases matter |
| [`Selden/SetAside.lean`](Selden/SetAside.lean) | The exchange rate |
| [`Selden/Price.lean`](Selden/Price.lean) | Records that reach the highest price |
| [`Selden/TestCase.lean`](Selden/TestCase.lean) | Asking first |
| [`Selden/Calculator.lean`](Selden/Calculator.lean) | A program that finds the price of any small record, proved correct |
| [`Selden/Examples.lean`](Selden/Examples.lean) | The two examples from this page |

There is an interactive version of the five-case example at [seldenlean.tech](https://seldenlean.tech/#workbench).

## The model and its limits

The model is John Horty's *reason model* of precedent ([2011](https://doi.org/10.1017/S1352325211000036), [2012 with Trevor Bench-Capon](https://doi.org/10.1007/s10506-012-9125-8), [2025](https://doi.org/10.1017/9781009356480)). A case is a list of facts that help the plaintiff, a list of facts that help the defendant, a winner, and the facts the court relied on. A new ruling may go either way as long as it does not contradict an old one. Two rulings for opposite sides contradict each other when each court had before it everything that the other relied on. [`consistent_iff_no_cycle`](Selden/Gap.lean) proves that this is the same as Horty's definition.

SeldenLean adds one thing, a record that can be read in several ways, and asks how much a single opinion must cite to hold up on all of them. In related work, [Odekerken, Bex and Prakken](https://doi.org/10.1007/s10506-024-09421-x) ask which outcomes hold up when the facts are uncertain, and [Rigoni](https://doi.org/10.1007/s10506-023-09384-5) models precedents with more than one interpretation.

Real courts also weigh facts, argue about when two facts are the same, and care which court decided the old case. None of that is modeled here. The records that reach the highest price were built to reach it. The proofs say what follows from the model. They do not say that the model is good law.

## About

Vinícius M. Pimenta directs the project. AI systems wrote most of the Lean code and drafted most of the text under his direction, and [`docs/research-metadata.yaml`](docs/research-metadata.yaml) names them. Lean checks a proof the same way whoever wrote it.

Versions up to [0.3.1](https://github.com/vinicius-pi/SeldenLean/tree/v0.3.1) were a much larger library with many side results. Version 0.4.0 was rewritten around the results on this page.

[How to cite](CITATION.cff) · [Apache 2.0](LICENSE) · [Contact](https://seldenlean.tech/#contact)
