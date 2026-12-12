# Edge inner products of a forest

Let $k$ be a field and let $G=([n],E)$ be a finite simple forest, where $[n]=\{1,\ldots,n\}$ and $n\ge1$. Write $\Delta(G)$ for its maximum vertex degree. For an integer $d\ge1$ form the polynomial ring $S=k[y_{i\ell}:i\in[n],\ 1\le\ell\le d]$. The Lovász–Saks–Schrijver ideal is

$$
L_G^k(d)=\left(\sum_{\ell=1}^d y_{i\ell}y_{j\ell}:\{i,j\}\in E\right)\subseteq S.
$$

Each generator is the ordinary dot product of the two rows at the ends of one edge. Conca and Welker prove:

- $L_G^k(d)$ is radical for every $d\ge1$.
- $L_G^k(d)$ is a complete intersection exactly when $d\ge\Delta(G)$.
- $L_G^k(d)$ is prime if and only if $d\ge\Delta(G)+1$.

There is no characteristic restriction. Here a forest means a graph without cycles, not necessarily connected. If it has no edges, $\Delta(G)=0$ and the generating family is empty.

## Depends on

- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md) and [Field](../../../../Algebra/rings-and-fields/field.md), for the vertex and coefficient data. Degree counts the edges incident to a vertex.
- [Radical of an ideal](../../../commutative-rings/products-and-powers-of-ideals/radical-of-ideal.md), for $I=\sqrt I$, and [Undergraduate ring theory: a reading guide](../../../commutative-rings/undergraduate-ring-theory-reading-guide.md), §3, for prime ideals.
- [Regular sequence on a module](../../../local-rings/regular-sequence.md), applied to $S$ as a module over itself. In this setting being a complete intersection means that the edge generators form a regular sequence (Conca–Welker, Remark 2.2, v2, p. 4).

## Proof depends on

- Conca–Welker, Theorem 6.1 (v2, pp. 13–14), for radicality of the ideal of multihomogeneous edge equations on a forest.
- Conca–Welker, Lemma 5.4(3) and Theorem 1.3, for the positive matching decomposition bound and its equality with maximum degree for forests; Proposition 4.4 and Theorem 1.1, for the complete bipartite subgraph obstruction and the relation between primeness and complete intersection (proof of Theorem 1.5, v2, p. 14).

## Expansion

Formalize the three clauses of Theorem 1.5, keeping the two different thresholds and both directions of each equivalence.

## Sources

- A. Conca and V. Welker, [*Lovász–Saks–Schrijver ideals and coordinate sections of determinantal varieties*](https://doi.org/10.2140/ant.2019.13.455), *Algebra & Number Theory* **13** (2019), no. 2, 455–484. Locators for [arXiv:1801.07916v2](https://arxiv.org/pdf/1801.07916v2): edge ideals on p. 1, Theorem 1.5 on p. 2 and its proof on p. 14.
