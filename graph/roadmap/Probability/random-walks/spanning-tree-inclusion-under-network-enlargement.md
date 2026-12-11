# Spanning-tree inclusion probabilities decrease under network enlargement

Let $K$ be a finite connected network with positive edge conductances, and let $H$ be a nonempty connected subgraph with the inherited conductances. Let $A$ be any subset of the edges of $H$. Write $T_H$ and $T_K$ for random spanning trees of their respective networks, each sampled with probability proportional to the product of the conductances of its edges. Then

$$
\mathbb P(A\subseteq T_H)\ge \mathbb P(A\subseteq T_K).
$$

Here the edges of $H$ are identified with the same edges of $K$; no vertices are identified when passing to the subgraph. Unit conductances give the uniform spanning tree convention.

## Depends on

- [Spanning trees of a finite subgraph](free-spanning-forests/spanning-trees.md)

## Proof depends on

- [Kirchhoff's weighted effective resistance formula](../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/kirchhoff-effective-resistance-formula-weighted.md)
- [Rayleigh's monotonicity law for effective resistance](../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/effective-resistance-anti.md)

## Sources

- I. Benjamini, R. Lyons, Y. Peres and O. Schramm, *Uniform spanning forests*, Ann. Probab. 29 (2001), 1–65, [§4, Corollary 4.3(a), p. 12](https://doi.org/10.1214/aop/1008956321), for inclusion of a specified edge set under passage to a subnetwork; Proposition 4.2 and the Rayleigh principle immediately preceding Corollary 4.3 for the proof dependencies.
