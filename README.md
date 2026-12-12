# Intersecting families with covering number at least four

**Nikolay Russkin** · [Preprint (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [arXiv source](paper/arxiv-source.tar.gz) · [Theorem index](docs/results.md) · [Verification record](VERIFICATION.md)

Let $k\ge1000$ and $n\ge3k-2$. If $\mathcal F$ is an intersecting family of $k$-subsets of $[n]$ and every cover has at least four points, then

$$
|\mathcal F| \le |C_4(n,k)|.
$$

Equality holds exactly when a permutation of the whole ground set carries $C_4(n,k)$ to $\mathcal F$. [Theorem 1.1](Tau4Covering/Article.lean#L92) quantifies over every realization and all families. [Every copy](Tau4Covering/Article.lean#L68) is admissible and has a four-point cover. A cover is a set meeting every member of the family.

Read the [statements printed by Lean](verification/article-types.txt) or the [comparison with the paper](docs/correspondence.md). The variables, hypotheses and conclusions are visible without installing Lean.

### The configuration

Take a centre outside three disjoint blocks $X,Y,Z$ of $k-1$ points. Mark two distinct points in each block. Enlarge $X$ by each marked point of $Y$, enlarge $Y$ from $Z$, and enlarge $Z$ from $X$. Keep these six edges and add every $k$-set through the centre meeting all six. This uses exactly $3k-2$ designated points. [Construction](Tau4Covering/Construction.lean) · [Closed formula](Tau4Covering/Paper.lean#L31)

[Frankl, Ota and Tokushige (1995)](https://doi.org/10.1016/0097-3165%2895%2990020-9) proved extremality for $k\ge9$ and sufficiently large $n$ depending on $k$. The theorem here covers every ground size on which the configuration fits for $k\ge1000$.

### Further results

* [Stability](Tau4Covering/ArticleStability.lean#L33) gives the two loss bounds, including the sharper linear constant $7/10000$, and a matching-order example. It excludes **containment** in any copy.
* [The lower window](Tau4Covering/ArticleStability.lean#L74) gives the exact answer for $n=2k+1+s$ and $k\ge10s+13$. It characterizes all maximizers. There are [at least $\lfloor k/6\rfloor$ isomorphism classes](Tau4Covering/WindowDesigns.lean#L96).
* The [Schönheim bound](https://doi.org/10.2140/pjm.1964.14.1405) gives a lower bound of $2^t-2$ on the number of edges of an intersecting core of covering number at least $t\ge3$ on at most $2k$ points. [Equality forces regularity](Tau4Covering/HalfEquality.lean). At covering threshold five on $2k+1$ points, [every maximizer](Tau4Covering/ArticleHigher.lean#L90) has 14 or 15 edges outside each maximum-degree point for every $k\ge122$. [Trimming the binary construction](Tau4Covering/RoundedCore.lean#L41) removes the divisibility assumption of [v1.0.0](https://github.com/BlackArcherr/tau4-covering/tree/v1.0.0).

### Reproduce the proofs

Use Linux with Bash, Python 3.10+ and [Elan](https://lean-lang.org/install/). Lean and mathlib are pinned to **v4.36.0**. From a terminal run

```sh
git clone --branch v1.2.0 --depth 1 https://github.com/BlackArcherr/tau4-covering.git
cd tau4-covering
scripts/verify.sh
```

This downloads the required mathlib cache, builds both default libraries, checks their import coverage, audits the named results for nonstandard axioms and checks the paper's Lean links. For an existing dependency cache use `scripts/verify.sh --cached`. To inspect the statements run `lake env lean scripts/read-statements.lean`. The build compares this output with the checked-in text. For additional kernel replays use `scripts/verify.sh --cached --paranoid` on Linux with working Bubblewrap.

The independent [nine-point calculation](docs/nine-points.md) in Appendix A has an additional, longer verification step. Run `scripts/verify-nine.sh 2` after the build. It generates ordinary Lean proofs of the resolution chains and proves [all three numbers in Proposition A.1](verification/nine/AppendixA.lean#L7) using the same extremal function as Theorem 1.1. The [terminal module](verification/nine/NinePointMaximum.lean) imports generated dependencies. The build alone proves the reduction to two certificates.

The [optional work on ranks 100 through 999](docs/window-certificates.md) has a separate status. No rank sweep is part of the preprint's proof. [Proof guide](docs/proof-guide.md) · [Correspondence with the earlier Russian manuscript](docs/manuscript.md)

### Citation and provenance

Please cite the [tagged source](https://github.com/BlackArcherr/tau4-covering/tree/v1.2.0) with the paper. [CITATION.cff](CITATION.cff) supplies software metadata. Code is licensed under [Apache-2.0](LICENSE), the paper under [CC BY 4.0](paper/LICENSE.md).

Claude contributed to the combinatorial arguments and an earlier Russian draft. OpenAI Codex developed the Lean proofs, the higher-threshold extension and the English exposition. The preprint describes the use of software. Formal verification establishes the Lean statements. Mathematical correspondence and priority remain matters for human review.
