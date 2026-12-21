# Twenty-seven readers

[`article6.csv`](article6.csv) has one row for each time one person read one judgment: 1,497 readings of 695 judgments by 27 people. Each row lists the requirements of a fair trial that the reader took to have been met and not met. A requirement that was met helps the State. One that was not met helps the applicant.

```sh
python3 data/article6.py
```

The report is in [`article6.txt`](article6.txt). It takes a fraction of a second and needs only Python.

## What it measures

**Disagreement.** Two readings of a judgment agree when they list the same requirements as met and the same as not met.

**Price.** Suppose the old loser's position comes up again and the old winner's reason is raised again. An opinion gets past the old judgment on every reading if and only if no reader thinks the old loser had *everything* the opinion cites. The hardest dispute to write for is one whose facts no reader credits together, although for any fewer of them some reader does. So the most it can cost to get past a judgment is the size of the largest such set of facts. The script computes that number for each judgment.

## What it cannot show

The annotators were asked which requirements explained the outcome. In the 204 judgments the State won, none of them ever marked a requirement as not met. In the 491 it lost, they marked 133 as met. The dataset was built to explain outcomes and does that well. It says very little about what the losing side had, and that is the only thing the price depends on.

For the same reason these judgments cannot contradict one another in the model. A contradiction needs facts on both sides of both cases. Earlier versions of this repository reported that no two judgments conflict. That is true, and it is true by construction.

## Source

The annotations are by Jack Mumford, Katie Atkinson and Trevor Bench-Capon and their annotators, released under CC0 at [jamumford/ECHR_Article6_ADM_Ascribe](https://github.com/jamumford/ECHR_Article6_ADM_Ascribe/tree/786da0935e9d996edf5d33188ea5be9ea5b204ce). The paper is [Combining a legal knowledge model with machine learning for reasoning with legal cases](https://doi.org/10.1145/3594536.3595158) (ICAIL 2023). The table keeps the 18 intermediate factors of their domain model and leaves out the 40 judgments that nobody annotated. To rebuild it from a clone of the source:

```sh
python3 data/article6.py --upstream ../ECHR_Article6_ADM_Ascribe
```

The judgment dates come from the Court's [HUDOC](https://hudoc.echr.coe.int/) database, © ECHR-CEDH. The responses they were taken from are in [version 0.3.1](https://github.com/vinicius-pi/SeldenLean/blob/v0.3.1/applications/inputs/hudoc-index.json).
