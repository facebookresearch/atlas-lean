# Associated primes at vertices of maximum degree

Let $R$ be a commutative Noetherian ring with identity. In $\Gamma_E(R)$, the vertices are the annihilator classes of nonzero zero divisors; two distinct classes are adjacent when the product of representatives vanishes. Suppose the graph has finitely many vertices and at least three. The degree of a vertex is its number of neighbors.

For **every** vertex $[x]$ of maximum degree, the ideal $\operatorname{ann}_R(x)$ is maximal under inclusion in the family

$$\mathcal F=\{\operatorname{ann}_R(y):y\in R,\ y\ne 0\}.$$

In particular, $\operatorname{ann}_R(x)$ is an associated prime of $R$ as a module over itself. Maximality here is relative to $\mathcal F$, not to all proper ideals of $R$.

## Depends on

- [The graph of zero divisors with equal annihilators identified](graph-of-annihilator-classes.md)
- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Degree of a vertex](../../../../GraphTheory/random-graphs/random-walks-on-infinite-graphs/vertex-degree.md)
- [Over a Noetherian ring, the annihilator of a nonzero element lies in an associated prime](../associated-primes-nonempty.md), for annihilators and associated primes of the regular module.

## Proof depends on

- [The unique highest-degree class has a maximal annihilator](unique-largest-degree.md)
- [Noetherian ring](../../noetherian-ring.md)
- [Maximal condition for Noetherian modules](../../noetherian-maximal-condition.md), for the family of annihilators containing the chosen one.
- [Over a Noetherian ring, the annihilator of a nonzero element lies in an associated prime](../associated-primes-nonempty.md), to identify maximal element annihilators.
- [Equal annihilators preserve the zero-product test](zero-product-under-equal-annihilators.md)
- [Degree comparison under inclusion of annihilators](degree-under-annihilator-inclusion.md)
- [Short paths between zero-divisor classes](short-paths-between-classes.md)
- [A missing edge among zero-divisor classes](nonadjacent-classes.md)

## Expansion

Handle tied maxima. For a chosen maximum-degree class $[x]$, take $\operatorname{ann}_R(y)$ maximal in $\mathcal F$ above $\operatorname{ann}_R(x)$. Compare the neighborhoods after deleting the opposite endpoint from each, accounting for the possible edge between $[x]$ and $[y]$. Under strict containment, split a witness in $\operatorname{ann}_R(y)\setminus\operatorname{ann}_R(x)$ according to whether its class is neither endpoint, $[y]$, or $[x]$. For each endpoint case check the sums with common neighbors, including nonvanishing and equality of classes. In the adjacent case, rule out a complete subgraph of size one more than the maximum degree using connectivity and non-completeness.

## Sources

- S. Spiroff and C. Wickham, [*A Zero Divisor Graph Determined by Equivalence Classes of Zero Divisors*](https://doi.org/10.1080/00927872.2010.488675), *Communications in Algebra* **39** (2011), no. 7, 2338–2348, [journal copy on Spiroff’s website](https://home.olemiss.edu/~spiroff/SpiroffWickhamCommAlg.pdf), Definition 1.1 and the family $\mathcal F$, p. 2339; Theorem 3.6 and proof, pp. 2346–2347. The published proof uses Lemma 1.2, pp. 2339–2340, Proposition 1.4, p. 2340, Proposition 1.10, p. 2342, Proposition 2.1, p. 2343, and Proposition 3.1, p. 2345. Proposition 1.5, p. 2341, is the non-completeness input for the alternative last step.
- S. Spiroff and C. Wickham, [*A zero divisor graph determined by equivalence classes of zero divisors*](https://arxiv.org/pdf/0801.0086v2), arXiv:0801.0086v2 (17 August 2009), Family of annihilators and Lemma 1.2, p. 2; Propositions 1.4 and 1.5, p. 3, 1.10, pp. 4–5, 2.1, pp. 5–6, and 3.1, p. 7; Theorem 3.6, stated on p. 8 and proved on pp. 8–9.
