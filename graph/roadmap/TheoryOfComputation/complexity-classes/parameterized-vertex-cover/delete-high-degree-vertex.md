# Deleting a high-degree vertex costs one unit of cover budget

Let $G$ be a finite simple graph, $b$ a positive integer and $v$ a vertex with $\deg_G(v)>b$. Write $G-v$ for the graph induced on the vertices other than $v$. Then $G$ has a vertex cover of size at most $b$ if and only if $G-v$ has one of size at most $b-1$.

## Depends on

- [Vertex cover of a simple graph](../../../GraphTheory/independence-and-domination/vertex-covers/is-vertex-cover.md)
- [Induced graphs](../../../GraphTheory/algebraic-graph-theory/graph-homomorphisms-and-homomorphism-counts/graph-homomorphisms-cores-and-covers/induce.md)
- [Degree at a vertex](../../../GraphTheory/graphs-subgraphs-homomorphisms/the-degree-sum-formula/degree.md)
- [Cardinality of a finite set](../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)

## Proof depends on

- [High-degree vertices lie in every small vertex cover](../../../GraphTheory/independence-and-domination/mem-of-card-le-of-lt-degree.md)

## Sources

- M. Cygan et al., [*Parameterized Algorithms*](https://parameterized-algorithms.mimuw.edu.pl/parameterized-algorithms.pdf#page=37), Springer, 2015, authors' version dated May 30, 2016, §2.1, p. 18 (safety), and §2.2.1, p. 21 (reduction VC.2 and the observation preceding it).
