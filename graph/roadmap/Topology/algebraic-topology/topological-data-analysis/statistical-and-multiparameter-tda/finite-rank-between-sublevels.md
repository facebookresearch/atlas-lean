# Finite rank between distinct sublevels

Let $X$ be a finite polyhedron, $f:X\to\mathbb R$ continuous, $k\ge0$ an integer and $F$ a field. Write $X_t=\{x\in X:f(x)\le t\}$. For every $s<t$ there is a finite subcomplex $Y$ of a subdivision of a triangulation of $X$ with

$$X_s\subseteq |Y|\subseteq X_t.$$

The map on singular homology induced by inclusion factors as

$$H_k(X_s;F)\longrightarrow H_k(|Y|;F)\longrightarrow H_k(X_t;F)$$

with finite-dimensional middle space. Thus each such map has finite rank, the q-tameness condition. No finiteness of the individual sublevel homology groups is assumed.

## Depends on

- [Singular homology functor](../../homology-cohomology/singular-homology-functor.md)

## Expansion

Subdivide until no simplex meets both level sets at $s$ and $t$. Use the closed simplices meeting $X_s$ and their faces. Supply finite-dimensionality of homology for a finite simplicial complex over a field.

## Sources

- F. Chazal, V. de Silva, M. Glisse, and S. Oudot, [*The structure and stability of persistence modules*](https://arxiv.org/pdf/1207.3674v3), arXiv:1207.3674v3 (2013), Theorem 2.22 and its proof, p. 36.
