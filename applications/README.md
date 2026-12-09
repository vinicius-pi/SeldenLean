# Article 6 annotations

The reproduction starts with 735 labeled records. Forty have no intermediate-factor annotations, leaving 695 for the cutoff sweep. The upstream non-violation label uses positive winning factors in this encoding, and the violation label uses negative winning factors. These names specify how the two files are encoded. They do not assign litigant roles to the parties in a judgment.

Clone the upstream dataset, then run the following from the SeldenLean root. The script reads Git blobs at the pinned commit and checks each SHA-256, so the dataset checkout can be on any branch.

```sh
git clone https://github.com/jamumford/ECHR_Article6_ADM_Ascribe.git ../article6-data
python applications/article6.py ../article6-data
```

Each factor has positive, negative, and absent votes. Equal positive and negative counts leave the factor unassigned. Otherwise the winning sign enters the mask if its count, divided by the total including absent votes, reaches the cutoff. All comparisons use exact integer arithmetic. For each of the 32 cutoffs the script reports coverage, nonempty winning ratios, opposite-label conflicts, and the minimum in-sample errors of a classifier restricted to the two masks. The last number sums the smaller label count in each class of identical masks.

The three-reading coverage table counts each ID once, by its number of nonempty winning ratios at ½, ¾, and 1. The script concerns signed masks. Historical ordering, the distinguishing-width spectrum, and the separate S3 certificate census require additional inputs. The input manifest records the four source blobs and the upstream CC0-1.0 license. The upstream records are retrieved separately. [Input manifest](article6-inputs.json) · [Pinned corpus](https://github.com/jamumford/ECHR_Article6_ADM_Ascribe/tree/786da0935e9d996edf5d33188ea5be9ea5b204ce)
