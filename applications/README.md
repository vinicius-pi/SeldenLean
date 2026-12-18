# Article 6 annotations

The reproduction starts with 735 labeled records. Forty have no intermediate-factor annotations, leaving 695 for the cutoff sweep. The upstream non-violation label uses positive winning factors in this encoding, and the violation label uses negative winning factors. These names specify how the two files are encoded. They do not assign litigant roles to the parties in a judgment.

Clone the upstream dataset, then run the following from the SeldenLean root. The script reads Git blobs at the pinned commit and checks each SHA-256, so the dataset checkout can be on any branch.

```sh
git clone https://github.com/jamumford/ECHR_Article6_ADM_Ascribe.git ../article6-data
python applications/article6.py ../article6-data
```

Each factor has positive, negative, and absent votes. Equal positive and negative counts leave the factor unassigned. Otherwise the winning sign enters the mask if its count, divided by the total including absent votes, reaches the cutoff. All comparisons use exact integer arithmetic. For each of the 32 cutoffs the script reports coverage, nonempty winning ratios, opposite-label conflicts, and the minimum in-sample errors of a classifier restricted to the two masks. The last number sums the smaller label count in each class of identical masks.

The three-reading coverage table counts each ID once, by its number of nonempty winning ratios at ½, ¾, and 1. The script concerns signed masks. Historical ordering, the distinguishing-width spectrum, and the separate S3 certificate census require additional inputs. The input manifest records the four source blobs and the upstream CC0-1.0 license. The upstream records are retrieved separately. [Input manifest](article6-inputs.json) · [Pinned corpus](https://github.com/jamumford/ECHR_Article6_ADM_Ascribe/tree/786da0935e9d996edf5d33188ea5be9ea5b204ce)

## Chronology, spectrum and certificate replay

From the repository root, supply the same upstream Git database and a new output directory.

```sh
python applications/reproduce.py ../article6-data article6-results
```

The command authenticates the four upstream blobs and three bundled inputs before calculation. It orders the annotated rows using the frozen HUDOC index, computes the distinguishing-width spectrum, then computes cutoff sensitivity using that fresh result. Read `spectrum.json` for the population, denominators, obstructions and certificate outcomes and `sensitivity.json` for the threshold sweep. The 118 eligible and 35 excluded pair masks exhaust 153 pairs. Five selected triple certificates have a separate denominator. The program validates frozen certificates on their inputs. Searching for new certificates or recollecting HUDOC metadata would be a different experiment. Neither chronology nor the sign assigned to a label resolves the authority of a Chamber relative to the Grand Chamber.

At the 3/4 reading the pooled chronological output has 695 consistent prefix queries. The reported width pairs are (1, 1) for 562 queries and (1, no finite witness) for 133. The Chamber rows split 543/130 and the Grand Chamber rows 19/3. The ID join finds nine multi-judgment application families and five mixed-label signed scenarios. These joins supply neither a referral finding nor an authoritative ratio. The output retains the individual IDs and date ordering for inspection.

The four upstream blob hashes are SHA-256 over exact blob bytes. Both reports also carry `input_sha256`: the exact-byte SHA-256 of every local file that shapes them, namely `replay/*.py`, `reproduce.py`, `inputs/*.json` and `article6-inputs.json`. `replay/provenance.py` is the single definition of that list, so a new module or bundled input is covered by its location. `article6.py` is outside it, since the replay never imports it. Generated reports use sorted JSON keys, UTF-8 and LF. Historical comparisons set aside only `input_sha256` and `input_sha256_convention` (`local_inputs_sha256`, four files, in v0.3.0) and check them separately. `tests/e2e_replay.py` compares every other field with v0.3.0 and rebuilds the v0.3.0 `spectrum.json` bytes from the current fields.

Field migration: v0.3.0 and v0.3.1 `spectrum.json` carry `local_inputs_sha256` (four files) and no `input_sha256`. Later reports carry `input_sha256` and `input_sha256_convention` and no `local_inputs_sha256`. `schema` stays 1 and names the analytical layout, which did not change. Readers detect the provenance layout separately:

```python
from replay.provenance import spectrum_inputs

inputs = spectrum_inputs(json.loads(Path("spectrum.json").read_bytes()))
```

`spectrum_inputs` raises unless exactly one layout is present. It selects a layout only. A verifier still checks the expected keys, each digest and the convention. The two maps are not comparable for equality, since `replay/spectrum.py` has different bytes. `sensitivity.json` already carried both fields. Only its file list and convention text changed.

Manifest authentication: `reproduce.py` checks the upstream blobs against `article6-inputs.json` and the bundled inputs against `inputs/checksums.json`. `census.py` also pins the census digest in code, and `cutoffs.py` pins the combined upstream digest. Neither manifest carries a signature or a digest of its own. Their anchor is the repository revision, and both reports now record their hashes. `tests/test_replay_inputs.py` checks that `checksums.json` lists exactly the bundled inputs and that `article6-inputs.json` agrees with the pinned commit and digests in the code. The Python interpreter, standard library and Git are not hashed. The HUDOC index contains selected metadata from the European Court of Human Rights, © ECHR-CEDH, reproduced for information and education under the Court’s terms. The upstream annotations carry CC0-1.0. The derived masks and triple certificates are project calculations. The code license applies separately. [Bundled input digests](inputs/checksums.json) · [Court copyright and disclaimer](https://www.echr.coe.int/copyright-and-disclaimer)

The optional Blueprint case tables reproduce the finite offline benchmark fixtures. Their counts do not establish out-of-sample prediction accuracy. The Moore projection benchmark compares finite projected records with an executable oracle. Offline replay measures agreement on those inputs. Evaluating a live model would require independently obtained predictions.

For a deterministic Moore replay, run the following commands from the repository root. The first writes the blinded items and the separate gold panels. The last recomputes the oracle values in Lean and checks them against Python.

```sh
python applications/moore_benchmark.py build --directory moore-results
lake build PrecedentLean.Projection
python applications/moore_benchmark.py lean-check --directory moore-results
```
