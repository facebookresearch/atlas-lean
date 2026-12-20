# Spanning-tree inclusion probabilities decrease under network enlargement

Let $K$ be a finite connected network with positive edge conductances, and let $H$ be a nonempty connected subgraph with the inherited conductances. Let $A$ be any subset of the edges of $H$. Write $T_H$ and $T_K$ for random spanning trees of their respective networks, each sampled with probability proportional to the product of the conductances of its edges. Then

$$
\mathbb P(A\subseteq T_H)\ge \mathbb P(A\subseteq T_K).
$$

Here the edges of $H$ are identified with the same edges of $K$; no vertices are identified when passing to the subgraph. Unit conductances give the uniform spanning tree convention.

## Depends on

- [Weighted spanning-tree law on a finite network](weighted-spanning-tree-law.md)

## Proof depends on

- [Conditional weighted spanning-tree law under contraction](conditional-weighted-spanning-tree-law-under-contraction.md)
- [Kirchhoff's edge-inclusion formula on a finite multigraph](kirchhoff-edge-inclusion-finite-multigraph.md)
- [Rayleigh's monotonicity law for effective resistance](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/effective-resistance-and-electrical-networks/effective-resistance-anti.md)

## Sources

- I. Benjamini, R. Lyons, Y. Peres and O. Schramm, *Uniform spanning forests*, Ann. Probab. 29 (2001), 1–65, [§4, Corollary 4.3(a), p. 12](https://doi.org/10.1214/aop/1008956321), for inclusion of a specified edge set under passage to a subnetwork; Theorem 4.1 and Proposition 4.2, pp. 9–10, and the Rayleigh principle on p. 12 for the proof dependencies.
