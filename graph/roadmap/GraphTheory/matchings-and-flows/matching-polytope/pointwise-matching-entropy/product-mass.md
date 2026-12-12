# Total mass of perfect-matching product weights

Let $G$ be a finite loopless multigraph with labelled edges, and $x$ a point of its labelled perfect-matching polytope, the convex hull of the perfect-matching indicators. For a perfect matching $M$ let $q_x(M)=\prod_{e\in M}x_e$, with an empty product of one. Then

$$
\sum_{M\text{ a perfect matching of }G}q_x(M)\le 1.
$$

This includes boundary points. Parallel edges count as different labels; on the empty graph the sole term is the weight of the empty matching.

## Depends on

- [Labelled perfect matching polytope](../labelled-perfect-matching-polytope.md)

## Proof depends on

- [Exactly one incident edge at every vertex](../is-labelled-perfect-matching-iff-card-in.md)

## Proof outline

Prove the stronger induction invariant that nonnegative edge weights with incident sum at most one at every vertex suffice. At a vertex, partition the matchings by the unique chosen incident edge. For an edge in that partition, remove its two endpoints and their incident edges. The residual weights still meet the incident-sum bound; hence their total matching-product weight is at most one. Multiply by the chosen edge weight and sum over incident edges. Feasible marginals have incident sum one.

## Sources

- OpenAI, [`matchingProduct_recursion`, the induction, and `matchingProduct_sum_le`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingEntropy/RefinedVariation.lean#L384-L448), used in the checked upper-bound proof.
