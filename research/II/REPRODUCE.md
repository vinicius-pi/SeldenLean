# Reproduction and review

The research candidate is additive. Use a separate worktree of SeldenLean
at `4fb3d0a1056180f3682c166888ce7f63c4ec52eb`. Copy the included
`research/` directory into that worktree. The Selden I files are supplied
because this candidate imports Policy and RepairIndex. There is no need to
replace any tracked module or change the release manifest. Use the archive
root to run `sha256sum -c SHA256SUMS` before copying.

## Quick checks

From the SeldenLean checkout on Linux with Python 3.10+ and Lean 4.35.0:

```bash
set -euo pipefail
sha256sum -c research/evidence/inputs.sha256
sha256sum -c research/II/evidence/protocol.sha256
python3 -B research/II/analyze.py
bash research/II/build.sh
out=.lake/build/lib/lean/research/II
"$out/checks"
"$out/validate"
lake env lean --run research/II/Bundle.lean > /tmp/selden-repairs.jsonl
cmp /tmp/selden-repairs.jsonl research/II/evidence/repairs.jsonl
python3 -B research/II/check_bundle.py /tmp/selden-repairs.jsonl
```

The validator compares both signs at horizons one and two for all 98 edits.
An untrusted accelerator can propose groups. Verify them with
`Language.equivalent G rep member h`. On false, run
`Language.separate G rep member h` and replay the resulting pair on the
two raw positions. The formal result is `Language.certified`. The executable
suite can be expensive because it builds and varies full trees.

## Full experiment

```bash
base=$(mktemp -d)
# Only if Rust is unavailable. This downloads two pinned upstream packages.
bash research/II/rust-toolchain.sh "$base/rust"
export RUSTC="$base/rust/local/bin/rustc"
bash research/II/reproduce.sh "$base/results"
lake check --paranoid --from-export "$base/results/II.ndjson"
python3 -B research/II/viewer.py "$base/inspect.html"
```

Rust 1.90.0 was used. If rustc is already installed, omit installation and
use the existing rustc or point RUSTC at it. No Cargo registry, external
model or remote host is required for the search. The optional installer is
specific to x86-64 Linux. Initial toolchain installation and Lake setup can
require network access. The measured experiment excludes compilation.
Run the paranoid check with the pinned toolchain's leanexport on PATH and a
working Linux sandbox. The Cloud run needed the outer executor's temporary
/run mount for the nested checker. A sandbox error must be resolved before
reporting a kernel pass.

The included II.ndjson covers 25 selected theorem roots in export.sh.
The results directory must be new. The script checks deterministic outputs
against the supplied evidence, regenerates the main and exploratory timings,
and records new medians. Machine timings will differ. The scripts were
exercised in stages, including a clean git-archive rebuild of the same
revision. The original library build and test suite passed. The fresh
build reproduced the export, observation controls, slice, repair bundle
and structural counts. The proof export was checked by all six bundled
kernels. The release comparator's published inventory still covers the
original portfolio. No independent statement comparator was configured for
the additional research roots.

## Independent checks and boundaries

* The [protocol digest](evidence/protocol.sha256) was recorded before the
  census. The strict subset, additional defendant-target width-two test,
  indexed replay comparison and general one-round construction are follow-ups.
* [analyze.py](analyze.py) validates all cells, phase order, counts, cache
  misses, repair costs, degree spectra and completeness of the two-horizon
  decisions. [check_bundle.py](check_bundle.py) reconstructs and checks the
  guard cases, legal menu and witness branches independently. The JSONL
  carries the full ordered source records per world, keys, unit deletion
  costs and exact advice. The schema is in [Bundle.lean](Bundle.lean).
* [Checks.lean](Checks.lean) supplies the width-two and same-outcome
  controls. [Examples.lean](Examples.lean) includes the public repair,
  duplicate-free change and two different target polarities.
* [Evidence](evidence/) includes CSV timing samples, process resource
  records, the Rust grid, raw certificates and local handoff receipts.
  Main timing rows contain time, factor count, cycle, mode, phase, edits,
  misses, nanoseconds. Ablation rows contain ablation, factor count, cycle,
  compression flag, edits, advice pairs, nanoseconds. Neither has a header.
  A validated row is same, factor count, edit index, 1, 2.
  In the census, dead_profiles includes horizon exhaustion. The checksum
  detects drift and has no role in semantic equality.
* The [Mason and Lodge rehearsal](handoff.py) requires the matching Python
  environments and sibling checkouts identified in [handoff.json](evidence/handoff.json).
  Run it separately with the Lodge environment, -B and a new absolute scratch
  directory outside the repositories. It stages Language.lean and a variant
  with an impossible theorem in disposable local Git repositories. The
  controlled command is the real pinned Lean compiler. The valid candidate
  reached WAITING_REVIEW. The false candidate reached BLOCKED_LOCAL_STATE
  with automatic retry disabled. The Lodge gate rejected a prohibited command,
  an out-of-scope write and unauthenticated stdout as proof. These are local
  controls and a local compiler receipt. They grant no merge authority.
* The HTML explorer contains the exported data. Use it offline. Its matrix
  shows the observed plaintiff branch and only fresh ratio columns.
  The 98 selection calculations were checked under Node. Visual rendering
  was not browser-tested.
