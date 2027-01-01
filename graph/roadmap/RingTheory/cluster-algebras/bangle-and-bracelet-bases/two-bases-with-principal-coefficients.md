# Two positive Laurent bases for an unpunctured surface cluster algebra

Let $S$ be a connected oriented Riemann surface with nonempty boundary. Let $M$ consist of finitely many marked points, all on the boundary, with at least one on each boundary component and **at least two in total**. Exclude disks with one, two or three marked points. Choose a triangulation $T$ and let $\mathcal A$ be the associated cluster algebra with principal coefficients at $T$. If $n$ is the number of arcs of $T$ (not counting boundary segments), then the coefficient semifield is $\mathbb P=\operatorname{Trop}(y_1,\ldots,y_n)$, the initial coefficient tuple is $(y_1,\ldots,y_n)$, and the ground ring is $\mathbb Z\mathbb P=\mathbb Z[y_1^{\pm1},\ldots,y_n^{\pm1}]$.

For each curve $c$ in one of the compatible collections, write $x_c$ for its surface Laurent polynomial. For an arc this is the corresponding cluster variable. For a closed curve in these collections, the numerator sums $x(P)y(P)$ over **good** matchings $P$ of the band graph, where $x(P)$ is the product of the variables labeling the edges selected by $P$ (a boundary-segment label contributes $1$) and $y(P)$ is its height monomial. The denominator is the crossing monomial, the product of the variables of arcs of $T$ crossed by $c$, with multiplicity (§3.2 of the source). Write $x_C=\prod_{c\in C}x_c$, counting occurrences, with empty product $1$.

The two sets

$$
\mathcal B^\circ=\{x_C:C\in\mathcal C^\circ(S,M)\},\qquad
\mathcal B=\{x_C:C\in\mathcal C(S,M)\}
$$

are each a basis of $\mathcal A$ as a module over $\mathbb Z\mathbb P$. Moreover, in the variables of **any** cluster, every member of either basis has a positive Laurent expansion: each coefficient is a sum of coefficient-group monomials with nonnegative integer multiplicities.

## Depends on

- [Bangles, bracelets and compatible curve collections](compatible-curve-collections.md), for the two index sets, the marked surface and its triangulation.
- [Cluster variables of a seed pattern](../seed-mutation-and-the-laurent-phenomenon/cluster-variables.md) and Musiker–Schiffler–Williams, Definitions 2.7 and 2.19 (v2, pp. 8, 10), for the principal coefficients and the signed adjacency matrix of $T$.
- [Laurent polynomials in the initial cluster](../seed-mutation-and-the-laurent-phenomenon/laurent-subalgebra.md), for integer exponents in the cluster variables; here their coefficients lie in $\mathbb Z\mathbb P$, not just in $\mathbb Z$.
- Musiker–Schiffler–Williams, Definitions 3.4–3.6, 3.8 and 3.11–3.14 (v2, pp. 18–21), for the band graph, the crossing monomial, matching weights and the assignment $c\mapsto x_c$. [Is Labelled Perfect Matching](../../../GraphTheory/matchings-and-flows/matching-polytope/is-labelled-perfect-matching.md) gives the underlying condition that each vertex is incident to exactly one selected edge. Definition 3.8 imposes the additional condition at the cut edge; see Remark 3.9 for the description before gluing.
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md), for the unique finite expansion of an algebra element in either basis over the ground ring.

## Proof depends on

- Definitions 3.8 and 3.11–3.14 (v2, pp. 19–21) give the matching weights in the arc and loop Laurent formulas. The arc–variable and triangulation–seed correspondences (Theorem 2.20, v2, p. 10) identify the triangulations indexing the expansions with the clusters in Theorem 1.1.
- Proposition 4.5 (v2, pp. 24–26) establishes membership in $\mathcal A$; Lemma 4.7 (pp. 27–28) proves spanning by smoothing intersections and passing between the two loop constructions.
- Theorems 5.1 and 6.13 and Corollary 6.14 (v2, pp. 28, 40) give the leading-term and $g$-vector arguments for linear independence over the ground ring.
- [Monic replacements of compatible loop powers](monic-replacements-of-compatible-loop-powers.md) transfers membership and spanning once the bracelet of each multiplicity is expressed as a monic polynomial of that degree in the simple loop. This transfer alone does not prove positivity.
- [Independence over Laurent coefficients from distinct constant terms in the coefficient variables](independence-from-distinct-coefficient-free-terms.md) applies to either family separately once its normalized terms of coefficient degree zero are single monomials with distinct exponents.
- [Nonnegative Laurent coefficients in every cluster](../seed-mutation-and-the-laurent-phenomenon/positivity-for-skew-symmetric-cluster-algebras/nonnegative-laurent-coefficients.md) covers arc variables for a skew-symmetric exchange matrix. Finite products of Laurent sums with nonnegative multiplicities have nonnegative multiplicities.

## Expansion

Check the principal-coefficient conventions against the source. For bangles, establish membership for simple loops and spanning by smoothing products of arc variables. For bracelets, verify the monic loop identities over the ground ring and transfer membership and spanning. Check the distinct leading exponents within each family, not between the families. For positivity in each cluster use the expansion in that cluster, with only good matchings for closed curves, rather than the signs of the change of basis.

## Sources

- G. Musiker, R. Schiffler and L. Williams, [*Bases for cluster algebras from surfaces*](https://doi.org/10.1112/S0010437X12000450), *Compositio Mathematica* **149** (2013), no. 2, 217–263. Locators for [arXiv:1110.4364v2](https://arxiv.org/pdf/1110.4364v2): Theorem 1.1, p. 4; ground ring and principal coefficients, §§2.1–2.2, pp. 6–8; surface conventions, Definitions 2.14–2.17, pp. 9–10; indexing and products, Definitions 3.16–3.19, pp. 21–22; basis proof, §§4–6.
