# Stellar equivalence of finite simplicial complexes

Let $A$ be a nonempty face of a finite abstract simplicial complex $K$, and let $a$ be a new vertex. Write $\Delta(A)$ for all subsets of $A$ and $\partial\Delta(A)$ for all proper subsets, including the empty set. For complexes $X,Y$ on disjoint vertex sets their join is $X\star Y=\{F\cup G:F\in X,\ G\in Y\}$.

A **stellar subdivision** at $A$ replaces the closed star $\Delta(A)\star\operatorname{link}_K(A)$ by

$$
\Delta(\{a\})\star\partial\Delta(A)\star\operatorname{link}_K(A).
$$

Here the link consists of the faces disjoint from $A$ whose union with $A$ is in $K$. Faces of $K$ outside the star are unchanged. The inverse operation is a **stellar weld**.

Two complexes are **stellar equivalent** if a finite sequence of stellar subdivisions, stellar welds and simplicial isomorphisms takes one to the other. The sequence may be empty.

## Depends on

- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Link](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/link.md)
- [Simplicial isomorphism of finite complexes](simplicial-isomorphism.md)

## Proof depends on

None.

## Sources

- W. B. R. Lickorish, [*Simplicial moves on complexes and manifolds*](https://arxiv.org/pdf/math/9911256v1), Geometry & Topology Monographs 2 (1999), 299–320, §2, p. 301, for joins, links and stars, and the start of §3, p. 303, for the moves and the equivalence they generate.
