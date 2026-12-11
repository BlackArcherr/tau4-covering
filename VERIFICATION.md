# Verification record for v1.1.0

Version 1.1.0 adds [a construction for arbitrary ranks](Tau4Covering/RoundedCore.lean) above the threshold in Theorem 10.2. The principal and supplementary exports are unchanged from [v1.0.0](https://github.com/BlackArcherr/tau4-covering/tree/v1.0.0).

## What was checked

The two default libraries import all **160** source modules in `Tau4Covering/`. Their [61 principal](verification/statement.txt), [114 supplementary](verification/statement-supplement.txt) and [19 additional](verification/statement-paper.txt) declarations have been inspected for axioms. The 83 line references produced by the preprint's Lean macros point at the named declarations. The nine-point upper bound has its own generated kernel proof, described below.

* Lean v4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`
* mathlib v4.36.0, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
* Only `propext`, `Quot.sound` and `Classical.choice` occur in the inspected axiom lists.
* A separate build directory starting with no project objects and reusing the pinned dependency packages reproduced all three NDJSON exports byte for byte. The release build and the separate object tree produced identical statement reports.

| Export | Bytes | SHA-256 |
| --- | ---: | --- |
| `tau4-proofs.ndjson` | 173950563 | `b78cb7510c55dd241f95ddcab381a066c3d0b11cd76ed21329af78e82dd5246c` |
| `tau4-supplement.ndjson` | 216514419 | `f768f8a4b0d81add80789b0d6e881fc935438ff98b2208ceebad6e1d942a6a8b` |
| `tau4-paper.ndjson` | 129289214 | `dc60f4d3bbc7f643da6e597162bf90e7bc1a9c95db0c6a505d8091f6f68fb9f8` |

The [principal export](verification/replay.txt) was accepted by all six kernels in a network-isolated Linux guest using Bubblewrap. Its hash is unchanged. For the [supplement](verification/replay-supplement.txt) and the [additional paper statements](verification/replay-paper.txt), the six kernels were run locally on our own exports with Lake's sandbox disabled because Bubblewrap could not start in the build container. These runs check proof terms but do not protect the checkers from untrusted input. The local command below uses Bubblewrap. [CI](scripts/replay-ci.sh) runs the same checkers in a read-only container with no network, mounting just the toolchain and the individual export. In CI, Lake’s warning refers to its own inner sandbox. The exports are generated locally and omitted from Git.

## Reproduction

From a clean checkout on Linux with Elan, Python 3.10+ and Bash, run

```sh
scripts/verify.sh
scripts/verify-nine.sh 2
```

The first command checks the two libraries, prints axiom reports in `.lake/build/` and runs the [audit](scripts/audit.py). The second builds the full proof of [Proposition A.1](verification/nine/NinePointMaximum.lean) with two workers. The initial full run checked 204 generated modules from source. Regenerating the proofs at v1.1.0 produced byte-identical Lean files. The terminal declaration was checked again using the previously built dependencies. [Axioms](verification/nine/axioms.txt) · [Derivation and instructions](docs/nine-points.md)

For independent kernel replays install Bubblewrap on a Linux host with working user namespaces. After the first command run

```sh
scripts/verify.sh --cached --paranoid
sha256sum .lake/build/tau4-*.ndjson
```

Lake replays each export with the Lean kernel, leanchecker-paranoid, lean4lean, nanoda, con-leche and con-ron. The large nine-point derivations are outside these three exports. The principal mathematical results do not depend on them. [Lake manual](https://lean-lang.org/doc/reference/4.36.0/Build-Tools-and-Distribution/Lake/) · [Workflow](.github/workflows/lean.yml)

## Limits of the claims

The [optional table for ranks 100 through 999](docs/window-certificates.md) has earlier exact executable checks and two saved kernel control examples. No claim of an unconditional kernel proof for the complete table is made here. No all-rank replay was run for this release. The analytic proofs in the preprint can use different intermediate bounds from the Lean proofs. The [theorem index](docs/results.md) identifies the mathematical statements to compare. Kernel checks do not establish priority or certify a human review of the prose.
