# Associated primes at vertices of maximum degree

Let $R$ be a commutative Noetherian ring with identity. In $\Gamma_E(R)$, the vertices are the annihilator classes of nonzero zero divisors; two distinct classes are adjacent when the product of representatives vanishes. Suppose the graph has finitely many vertices and at least three. The degree of a vertex is its number of neighbors.

For **every** vertex $[x]$ of maximum degree, the ideal $\operatorname{ann}_R(x)$ is maximal under inclusion in the family

$$\mathcal F=\{\operatorname{ann}_R(y):y\in R,\ y\ne 0\}.$$

In particular, $\operatorname{ann}_R(x)$ is an associated prime of $R$ as a module over itself. Maximality here is relative to $\mathcal F$, not to all proper ideals of $R$.

## Depends on

- [The graph of zero divisors with equal annihilators identified](graph-of-annihilator-classes.md), for the vertex classes and their adjacency.
- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors-and-width-parameters/graph-minors/fin-graph.md) and [Degree of a vertex](../../../../GraphTheory/random-graphs/random-walks-on-infinite-graphs/vertex-degree.md), for counting neighbors in the finite graph.
- [Over a Noetherian ring, the annihilator of a nonzero element lies in an associated prime](../associated-primes-nonempty.md), for the family of element annihilators and the associated primes of the regular module.

## Proof depends on

- [Noetherian ring](../../noetherian-ring.md), to choose an inclusion-maximal annihilator containing $\operatorname{ann}_R(x)$.
- [Over a Noetherian ring, the annihilator of a nonzero element lies in an associated prime](../associated-primes-nonempty.md), to identify a maximal element annihilator as an associated prime.
- Spiroff–Wickham, Proposition 2.1 (v2, pp. 5–6) and Proposition 3.1 (p. 7), compare degrees along annihilator inclusions and treat a unique highest-degree vertex.
- For ties, the proof of Theorem 3.6 (v2, pp. 8–9) uses connectivity (Proposition 1.4), adjacency involving associated primes (Lemma 1.2) and the exclusion of finite regular graphs with more than two vertices (Proposition 1.10).

## Expansion

Follow the unique-maximum and tied-maximum cases of Theorem 3.6 (v2, pp. 8–9).

## Sources

- S. Spiroff and C. Wickham, [*A zero divisor graph determined by equivalence classes of zero divisors*](https://doi.org/10.1080/00927872.2010.488675), *Communications in Algebra* **39** (2011), no. 7. Locators are for the authors’ [arXiv:0801.0086v2](https://arxiv.org/pdf/0801.0086v2): Theorem 3.6, stated on p. 8 and proved on pp. 8–9, with the family of annihilators specified on p. 2.
