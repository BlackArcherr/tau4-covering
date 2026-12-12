# From the preprint to Lean

The [PDF](../paper/main.pdf) links directly to the lines of the tagged version. The namespace `Tau4Covering.Article` uses the notation of the article. The [Lean output](../verification/article-types.txt) shows the definitions and public statements. A [comparison by theorem](correspondence.md) explains the quantifiers, signs and equality conditions.

## How to read the statements

* [Basic](../Tau4Covering/Basic.lean) defines `Family`, `Covers`, `CoverAtLeast`, `coversOf` and `away`. The last is the core at a point, including all edges missing that point. A critical subfamily is a different object.
* [Construction](../Tau4Covering/Construction.lean) defines the three marked blocks and the completed family. [Statement](../Tau4Covering/Statement.lean) defines isomorphism by a permutation of the whole ground. [Relabelling](../Tau4Covering/Relabel.lean) proves that the choice of blocks does not affect the isomorphism class.
* [OffReference](../Tau4Covering/SecondMaximum.lean) includes all three admissibility conditions and exclusion from every copy, even as a subfamily. [SixCompletion](../Tau4Covering/WindowTheorem.lean#L14) existentially quantifies both the centre and the core. [HalfAdmissible](../Tau4Covering/HalfDeficits.lean) takes the covering threshold as an argument.

## Formal results

| Preprint | Formal content and entry point |
| --- | --- |
| Theorem 1.1 | [All configurations and maximizers](../Tau4Covering/Article.lean#L92), [every copy has covering number four](../Tau4Covering/Article.lean#L68), [size formula](../Tau4Covering/Paper.lean#L31) |
| Theorem 1.2 | [Rational losses and witness](../Tau4Covering/ArticleStability.lean#L33). The implications overlap at the boundary. [Large-ground second maximum](../Tau4Covering/SecondMaximum.lean) and [linear second maximum](../Tau4Covering/Paper.lean) |
| Theorem 1.3 | [Existence, bound and all equality cases](../Tau4Covering/ArticleStability.lean#L74), [number of isomorphism classes](../Tau4Covering/WindowDesigns.lean#L96) |
| Lemmas 2.1–2.2 | [Disjoint block comparison](../Tau4Covering/TransversalBound.lean#L130), [integer diversity theorem](../Tau4Covering/FullDiversity.lean). [Inclusion–exclusion and Pascal's identity](../Tau4Covering/BoxIdentities.lean) |
| Lemma 3.1 | [Linear bound including equality at the threshold](../Tau4Covering/ExactMargins.lean), [half-tail bound](../Tau4Covering/SmallCore.lean), [quadratic comparison](../Tau4Covering/QuadraticGap.lean), [iterated peeling](../Tau4Covering/PeelingTail.lean) |
| Lemma 4.1 and Table 1 | [Critical gap](../Tau4Covering/SharpLinearMargin.lean), [reference error](../Tau4Covering/ClusterAccuracy.lean), [listed triples](../Tau4Covering/ListedTriples.lean), [classification](../Tau4Covering/ClusterClassification.lean), [seven row bounds](../Tau4Covering/ClusterRows.lean) |
| Equation (10), Lemma 5.1 | [Three nonnegative losses](../Tau4Covering/ThreeLosses.lean), [short and missed rows](../Tau4Covering/CountingScheme.lean), [three-part partition](../Tau4Covering/LongStructure.lean). The parameters for the displayed lemma are 4 and 8. |
| Lemmas 6.1–6.2 and Proposition 6.3 | [Orientation](../Tau4Covering/Petals.lean), [three exceptional comparisons](../Tau4Covering/ExceptionalCount.lean), [conditional comparison](../Tau4Covering/DefectCertificate.lean) and [its unconditional application](../Tau4Covering/CoreComparison.lean) |
| Lemma 7.1, equations (11)–(12) | [Box estimates](../Tau4Covering/GeometricBox.lean), [uniform structural ratios](../Tau4Covering/StructuralRatios.lean), [normalized inequalities](../Tau4Covering/AnalyticDefects.lean), [unit defect](../Tau4Covering/UnitMargins.lean), [actual binomial comparisons](../Tau4Covering/DefectNumbers.lean) |
| Lemma 8.1 and the tail estimate | [Extra edge](../Tau4Covering/SharpExtraEdge.lean#L158) and [explicit error bound](../Tau4Covering/TailApproximation.lean) |
| Lemmas 9.1–9.2 | [Support](../Tau4Covering/HalfGround.lean), [close pairs and Bonferroni](../Tau4Covering/WindowPairs.lean), [distance](../Tau4Covering/SixDistance.lean) |
| Theorem 9.3 | [Positive rational margin and stability](../Tau4Covering/ArticleStability.lean#L98), [seven-edge example](../Tau4Covering/ArticleStability.lean#L114) |
| Proposition 9.4 | [Attainment of the rounded distance](../Tau4Covering/WindowConstruction.lean), [failure of the formula beyond the stated point](../Tau4Covering/WindowFamilies.lean) |
| Theorems 10.1–10.2 and Corollary 10.3 | [Schönheim bound](../Tau4Covering/ArticleHigher.lean#L30), [general deficit and two consecutive sizes](../Tau4Covering/ArticleHigher.lean#L55), [threshold five](../Tau4Covering/ArticleHigher.lean#L90), [regularity at equality](../Tau4Covering/HalfEquality.lean), [binary core](../Tau4Covering/BinaryCore.lean), [completion](../Tau4Covering/HigherCover.lean) and [rounding for arbitrary ranks](../Tau4Covering/RoundedCore.lean) |
| Section 11 and Table 2 | [Cyclic pairs](../Tau4Covering/CyclicRealization.lean), [five-edge cores](../Tau4Covering/FiveBlocks.lean), [rank-20 witnesses](../Tau4Covering/ExampleTable.lean) and [weighted incidence types](../Tau4Covering/WeightedFive.lean) |
| Proposition A.1 | [All three maxima](../verification/nine/AppendixA.lean#L7). [Seven, eight and the lower bound on nine points](../Tau4Covering/FourSets.lean). The [unconditional nine-point theorem](../verification/nine/NinePointMaximum.lean#L9) needs the [separate kernel build](nine-points.md). |

## Scope

All numbered mathematical results have Lean proofs. The proofs of some inequalities use discrete estimates in place of calculus. The index maps theorem statements. Intermediate estimates may differ between the two proofs. Assertions of priority, numerical search histories and open questions carry no formal claim. The intermediate rank-20 examples give attainable deficits. They do not certify optimality. The optional lower-rank sweep is [documented separately](window-certificates.md).
