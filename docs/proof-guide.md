# A proof guide to the covering-number-four theorem

**Theorem.** For $k\ge1000$ and $n\ge3k-2$, an intersecting family of $k$-subsets of $[n]$ with covering number at least four has at most $|C_4(n,k)|$ members. Equality holds precisely for the copies of $C_4(n,k)$ under a permutation of $[n]$.

This guide follows the checked Lean proof. Write $\mathcal T_r(G;V)$ for the $r$-subsets of $V$ that meet every edge of $G$. On a ground of $N$ points write $\nu_N^r(s_1,\ldots,s_j)$ for the number of $r$-sets meeting each of $j$ disjoint blocks of the indicated sizes.

## 1. The equality case

Choose a centre $x_0$ and disjoint $(k-1)$-sets $X,Y,Z$ outside it. Let $x_1,x_2$, $y_1,y_2$ and $z_1,z_2$ be two marked points in the respective blocks. The edges avoiding the centre are exactly

$$
X\cup\{y_1\},\ X\cup\{y_2\},\quad
Y\cup\{z_1\},\ Y\cup\{z_2\},\quad
Z\cup\{x_1\},\ Z\cup\{x_2\}.
$$

Denote this core by $G_0$. Adjoining the centre to every member of $\mathcal T_{k-1}(G_0;[n]\setminus\{x_0\})$ completes $C_4$. Its underlying configuration occupies $1+3(k-1)=3k-2$ points. For $k\ge7$ the code proves that its six core edges are distinct, the completed family is intersecting, every cover has at least four points, and $\{x_0,x_1,y_1,z_1\}$ is a cover. All choices of labels are related by a permutation of the entire ambient type `Fin n`. [Construction](../Tau4Covering/Construction.lean#L183) · [Existence on the boundary](../Tau4Covering/Statement.lean#L56) · [Relabelling](../Tau4Covering/Relabel.lean#L112).

## 2. Reduce to a critical core

It suffices to classify a competing family $\mathcal F$ with at least $|C_4|$ edges. At a point $x$, let $V=[n]\setminus\{x\}$ and $G=\{A\in\mathcal F:x\notin A\}$. Removing $x$ from a member through $x$ gives a $(k-1)$-cover of $G$. Every cover of $G$ extends by $x$ to a cover of $\mathcal F$. Hence $\tau(G)\ge3$ and

$$
|\mathcal F|\le |G|+|\mathcal T_{k-1}(G;V)|.
$$

Choose an inclusion-minimal $M\subseteq G$ with covering number at least three. Removing an edge from $M$ leaves a cover of size at most two, and every cover of $G$ covers $M$. If $G$ contains $G_0$ and an extra edge, the extra edge misses a three-point cover of $G_0$. Extending this witness outside the extra edge excludes at least $\binom{n-k-4}{k-4}$ transversals. This rules out extra edges once the bound on $|G|$ is available. If $G=G_0$, the initial inequality and the size assumption force the full completion. [Reduction to a core](../Tau4Covering/Star.lean#L138) · [Extra-edge loss](../Tau4Covering/ExtraEdge.lean#L129) · [Rigidity](../Tau4Covering/Rigidity.lean#L19).

## 3. The range $3k-2\le n\le12k$

Choose a point of maximum degree. Its core has fewer than $\binom{n-k+13}{14}$ edges. To prove this, take the lower shadow of the complementary core and compare with a colex initial segment using Kruskal–Katona. Counting inclusions on successive ground sizes gives two possibilities. In the first the shadow is already too large for a competitor. In the second the average-degree inequality and Erdős–Ko–Rado give a deficit that exceeds the deficit of $C_4$. The needed binomial comparisons hold uniformly, including both endpoints. [Shadow comparison](../Tau4Covering/Shadow.lean#L72) · [Small-core theorem](../Tau4Covering/LinearSmallCore.lean#L46) · [Binomial estimates](../Tau4Covering/LinearBounds.lean#L47).

Put $b=n-1-k$ and $U=\binom{b}{k-1}$. Count the $(k-1)$-sets on $V$ that miss at least one core edge. One edge is missed by exactly $U$ sets. A private two-point cover for each deleted edge shows that at least 400 critical edges already produce an excess of at least $U/2000$ over the reference loss. Below this cutoff, group edges into connected components by joining pairs at distance $|A\setminus B|\le250$. Across components the non-transversal families overlap so little that their separate counts give a useful lower bound on the total. An empty common intersection in a component also costs too much. A core below the required loss gap therefore has three or four components, each with a common point. [Private extensions](../Tau4Covering/Critical.lean#L73) · [400-edge cutoff](../Tau4Covering/LargeCore.lean#L88) · [Clusters](../Tau4Covering/Clusters.lean#L157) · [Remaining possibilities](../Tau4Covering/LinearExceptions.lean#L45).

The sizes and shapes of the components decide the remaining cases. For example, among five intersecting edges with covering number at least three, a point cannot belong to three edges. Otherwise the other two can be covered by their common point. This forces any pair to be at distance at least three. In the full comparison the only surviving shape consists of three adjacent pairs. Each pair has a $(k-1)$-point common part and two one-point petals. Intersection and the covering constraint force the petals to point cyclically into the other common parts. This recovers $G_0$. [Five- and six-edge restrictions](../Tau4Covering/FewEdges.lean#L61) · [Petal orientation](../Tau4Covering/Petals.lean#L149) · [Linear-range theorem](../Tau4Covering/LinearTheorem.lean#L77).

## 4. The range $n\ge12k$

For a competing family there is a point with $10|G|\le\binom{n-1-k}{k-4}$. Through $n=2k^2$ the proof uses shifts, bounds for two-intersecting sections and the lower-shadow comparison. Above $2k^2$, edges are shrunk to minimal covers and the largest remaining rank is peeled off successively. Branching bounds control how many of the original edges the discarded layers can generate. These arguments prove the small-core estimate within Lean. [Shift and shadow dichotomy](../Tau4Covering/DiversityDichotomy.lean#L18) · [Peeling](../Tau4Covering/PeelingTail.lean#L53) · [Small-core theorem](../Tau4Covering/SmallCore.lean#L160).

**Lemma U.** On $v$ points, suppose each edge of a family has size at most $m$ and every transversal has size at least $t$. If $v\ge tm$, its number of $r$-transversals is at most that of $t$ disjoint $m$-sets. The proof splits the transversals by the first chosen point in a fixed edge. Reserving this point lowers the covering threshold by one on the remaining branch. The Lean proof also works for families of unequal edge sizes. [Partition and induction](../Tau4Covering/TransversalBound.lean#L130) · [Disjoint block counts](../Tau4Covering/BoxCount.lean#L62).

Now $N=n-1$, $v=N-k$, and $D_1=\nu_v^{k-2}(k,k)$. Comparison with $G_0$ forces the difference between $\nu_N^{k-1}(k,k,k)$ and $|\mathcal T_{k-1}(M;V)|$ to be strictly smaller than $3D_1$. An intermediate-sized pair intersection already consumes this budget. So do eight suitably chosen missed points. It follows that $M$ splits into three nonempty classes with pairwise disjoint common parts of size at least $k-15$. The bounds used here are inequalities for exact finite sums. [Overlap loss](../Tau4Covering/ShortRows.lean#L60) · [Eight missed points](../Tau4Covering/MissingPoints.lean#L73) · [Three-part theorem](../Tau4Covering/LongStructure.lean#L64).

## 5. Compare the three defects

The defect of a common part of size $s$ is $k-s$. A transversal meeting all three common parts contributes to a single block count. A transversal missing a part must hit every petal of that class. Two petal choices and one full-edge choice bound such transversals, and Lemma U gives a second bound. The numerical estimates compare these upper bounds with the gain from enlarging a shortened part to $k-1$. Three defects equal to one give the FOT configuration. The ordinary remaining patterns leave a strict gap. [Petal tail bounds](../Tau4Covering/PartTails.lean#L93) · [Finite binomial estimates](../Tau4Covering/DefectNumbers.lean#L187) · [Ordinary patterns](../Tau4Covering/OrdinaryDefects.lean#L35).

The exceptional pattern has defects $(0,1,2)$. Regard the two-point petals of the third class as graph edges. Each joins the first two parts, apart from one possible edge internal to the first part. A mixed pair cannot cover the graph, since it would cover the entire core. There are at most two distinct pair covers. Branching twice gives at most four candidate pairs. Each failed pair needs one of two further points. Counting at most two successful pairs and the remaining triples gives an error of at most $7\binom{v-1}{k-4}$ in the comparison. The reference tail is at least $8\binom{v-1}{k-4}$, which suffices for extremality. [Pair covers and branching](../Tau4Covering/PairCovers.lean#L146) · [Exceptional comparison](../Tau4Covering/ExceptionalCount.lean#L170) · [Final assembly](../Tau4Covering/Main.lean#L17).

## Literature and provenance

The reference construction and its sufficiently-large-ground extremality are due to Peter Frankl, Katsuhiro Ota and Norihide Tokushige. The source manuscript adapts techniques used in Andrey Kupavskii's treatment of covering number three. Its diversity citation is the theorem of Andrey Kupavskii and Dmitriy Zakharov. The Lean development supplies the bounds required by the present proof directly. [Frankl–Ota–Tokushige (1995)](https://doi.org/10.1016/0097-3165%2895%2990020-9) · [Kupavskii](https://arxiv.org/abs/2405.02621) · [Kupavskii–Zakharov](https://arxiv.org/abs/1611.03129).

Claude assisted in constructing and reviewing the source manuscript. Codex produced the formal proof and this guide. The public theorem to inspect is `Tau4Covering.attained_unique_maximum`. The English exposition and bibliographic priority await human review.
