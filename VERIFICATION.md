# Verification record for v1.0.0

## What was checked

The two default libraries import all **159** source modules in `Tau4Covering/`. Their [61 principal](verification/statement.txt), [114 supplementary](verification/statement-supplement.txt) and [15 additional](verification/statement-paper.txt) declarations have been inspected for axioms. The 81 line references produced by the preprint's Lean macros point at the named declarations. The nine-point upper bound has its own generated kernel proof, described below.

* Lean v4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`
* mathlib v4.36.0, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
* Only `propext`, `Quot.sound` and `Classical.choice` occur in the inspected axiom lists.
* A separate build directory starting with no project objects and reusing the pinned dependency packages reproduced all three NDJSON exports byte for byte. The library version field was bumped from 0.1.0 to 1.0.0 for release. The release build and the separate object tree produced identical statement reports.

| Export | Bytes | SHA-256 |
| --- | ---: | --- |
| `tau4-proofs.ndjson` | 173950563 | `b78cb7510c55dd241f95ddcab381a066c3d0b11cd76ed21329af78e82dd5246c` |
| `tau4-supplement.ndjson` | 216514419 | `f768f8a4b0d81add80789b0d6e881fc935438ff98b2208ceebad6e1d942a6a8b` |
| `tau4-paper.ndjson` | 121432887 | `311686b13d3580fdefc1796d136538e131ceafb76d54e1562a32d7bcdc09bba2` |

The [principal export](verification/replay.txt) was accepted by all six kernels in a network-isolated Linux guest using Bubblewrap. Its hash is unchanged. For the [supplement](verification/replay-supplement.txt) and the [additional paper statements](verification/replay-paper.txt), the six kernels were run locally on our own exports with Lake's sandbox disabled because user namespaces are unavailable in the build container. These runs check proof terms but do not protect the checkers from untrusted input. The workflow below uses the sandbox. The exports are generated locally and omitted from Git.

## Reproduction

From a clean checkout on Linux with Elan, Python 3.10+ and Bash, run

```sh
scripts/verify.sh
scripts/verify-nine.sh 2
```

The first command checks the two libraries, prints axiom reports in `.lake/build/` and runs the [audit](scripts/audit.py). The second builds the full proof of [Proposition A.1](verification/nine/NinePointMaximum.lean) with two workers. On this release all 204 generated modules, including `NinePointMaximum`, were checked from source. Regeneration after the version bump produced identical Lean files and the terminal declaration was checked again. [Axioms](verification/nine/axioms.txt) · [Derivation and instructions](docs/nine-points.md)

For independent kernel replays install Bubblewrap on a Linux host with working user namespaces. After the first command run

```sh
scripts/verify.sh --cached --paranoid
sha256sum .lake/build/tau4-*.ndjson
```

Lake replays each export with the Lean kernel, leanchecker-paranoid, lean4lean, nanoda, con-leche and con-ron. The large nine-point derivations are outside these three exports. The principal mathematical results do not depend on them. [Lake manual](https://lean-lang.org/doc/reference/4.36.0/Build-Tools-and-Distribution/Lake/) · [Workflow](.github/workflows/lean.yml)

## Limits of the claims

The [optional table for ranks 100 through 999](docs/window-certificates.md) has earlier exact executable checks and two saved kernel control examples. No claim of an unconditional kernel proof for the complete table is made here. No all-rank replay was run for this release. The analytic proofs in the preprint can use different intermediate bounds from the Lean proofs. The [theorem index](docs/results.md) identifies the mathematical statements to compare. Kernel checks do not establish priority or certify a human review of the prose.
