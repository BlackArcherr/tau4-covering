# Checking the mathematical statements against Lean

Start with the [statements printed by Lean](../verification/article-types.txt). Run `lake env lean scripts/read-statements.lean` after building the project to reproduce them. The default verification script checks the output against the stored text. This catches changes to definitions and theorem types. Comparing the meanings of the paper and the code still requires reading both.

## Common definitions

The ground set is `Fin n`, labelled from zero. The order of the labels plays no role. A family is a finite set of finite sets, so there are no repeated edges. [Admissible](../Tau4Covering/Article.lean#L21) requires every member to have size $k$, every pair to meet, and every hitting set to have at least $t$ elements. Pairwise intersection includes testing an edge against itself. All ranks in the statements below are positive. [The equivalence of the two cover conditions](../Tau4Covering/Article.lean#L32) also applies without a uniformity hypothesis.

[The extremal function](../Tau4Covering/Article.lean#L26) takes the finite supremum of admissible cardinalities. Lean uses zero for the empty class. The paper only assigns a maximum when a family exists. [Maximizer](../Tau4Covering/Article.lean#L29) includes admissibility. Its [equivalent formulation](../Tau4Covering/Article.lean#L59) compares sizes with all admissible families. This is stronger than maximality under inclusion.

## Theorem 1.1

* [The main statement](../Tau4Covering/Article.lean#L92) asserts existence of a configuration and quantifies over every choice of centre, blocks and marked points. The ranges include $k=1000$ and $n=3k-2$.
* [Relabelling](../Tau4Covering/Relabel.lean#L112) sends the centre, core and completed family to those of any other configuration. [IsCopy](../Tau4Covering/Statement.lean#L45) uses a permutation of all $n$ points, including unused points.
* The equivalence between a maximizer and a copy applies to every family. The forward implication uses [extremality](../Tau4Covering/Main.lean#L17). For the converse, [copy_admissible](../Tau4Covering/Article.lean#L68) transports sizes, intersections and covers under a permutation. It also transports a four-point cover, proving the exact covering number for every copy.

## Theorems 1.2, 1.3 and 9.3

[Outside](../Tau4Covering/ArticleStability.lean#L15) excludes containment in **any** maximizer. In particular removing a single edge from a maximizer cannot produce a competing example. [outside_iff](../Tau4Covering/ArticleStability.lean#L18) identifies that condition with exclusion from every permuted reference family in Theorem 1.2.

[Stability](../Tau4Covering/ArticleStability.lean#L33) computes the loss and both binomial differences in the rationals. The two implications at $n=12k$ both apply. Their bounds are $7U/10000$ and $T/2$. The conclusion also includes the uniform $T/1250$ and a family in the same class attaining loss $D_2-1<T$. The theorem does not determine the exact second maximum.

[The lower window](../Tau4Covering/ArticleStability.lean#L74) uses $n=2k+1+s$ and $10s+13\le k$ with $s$ natural. Here $b=k+s$. Moving $6U$ to the left of the size equation avoids truncated subtraction. [SixCompletion](../Tau4Covering/WindowTheorem.lean#L14) quantifies over all centres and all six-edge cores missing that centre. The equivalence holds for arbitrary families. Its converse uses the [admissibility and count of every completion](../Tau4Covering/WindowTheorem.lean#L19). The final witnesses are indexed by `Fin (k/6)` and are pairwise nonisomorphic maximizers.

[Window stability](../Tau4Covering/ArticleStability.lean#L98) uses the same exclusion condition. It gives positivity without assuming an outside family exists. [The margin](../Tau4Covering/ExactMargins.lean#L29) is $k-23/2$ at zero and the stated minimum of two rational quantities minus $6s+7$ otherwise. [The example](../Tau4Covering/ArticleStability.lean#L114) has loss $k-2$ at $s=0$.

## Theorems 10.1, 10.2 and Corollary 10.3

The variable $t$ in [Theorem 10.1](../Tau4Covering/ArticleHigher.lean#L30) is the threshold on the core. For an ambient family in [Theorem 10.2](../Tau4Covering/ArticleHigher.lean#L55) it becomes $t+1$. The numerical lower bound for the core follows from [Schönheim's Theorem I](https://msp.org/pjm/1964/14-4/pjm-v14-n4-p29-s.pdf#page=4) applied to complements. The equality conclusion includes full support and the degree of every point.

[The degree identity](../Tau4Covering/ArticleHigher.lean#L17) shows that the maximum-degree condition selects exactly the points with the fewest avoiding edges. The quantifier includes every tied point. The existence branch allows divisibility **or** the large-rank inequality. The two-size conclusion only needs the large-rank inequality and the size threshold. [Its specialization to maximizers](../Tau4Covering/ArticleHigher.lean#L79) removes the size hypothesis. The internal inequality $2^t+2\le k$ follows from the numerical threshold for $t\ge3$.

[Corollary 10.3](../Tau4Covering/ArticleHigher.lean#L90) has an upper bound from rank 16, an example for multiples of eight or ranks at least 122, and a conclusion for every maximizer at every rank from 122. The disjunction 14 or 15 does not assert that both sizes occur.

## Proposition A.1

[The proposition](../verification/nine/AppendixA.lean#L7) states $c(7,4,4)=35$, $c(8,4,4)=35$ and $c(9,4,4)=41$ in the same notation. [FourAdmissible](../Tau4Covering/FourSets.lean#L13) fixes both the rank and the covering threshold at four. [The conversion](../Tau4Covering/Article.lean#L110) needs an attaining example and an upper bound for **all** admissible competitors.

The ordinary library build checks the nine-point witness and a reduction to two finite refutations. Run `scripts/verify-nine.sh 2` to check the [unconditional conclusion](../verification/nine/NinePointMaximum.lean#L9) and the proposition. This verifies 204 generated modules, including the mapping from the mathematical formula to the concrete clauses. The proof uses resolution rules proved in Lean and has no assumption about a SAT solver's answer. [Reproduction details](nine-points.md)
