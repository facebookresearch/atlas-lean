# Smoothness in normed spaces

Let $E$ and $F$ be normed vector spaces over a nontrivially normed field $k$, with their identity charts and models without boundary. Let $n$ be a nonnegative integer, $\infty$ (smooth regularity) or $\omega$ (analytic regularity). For a function $f:E\to F$ and any subset $S\subseteq E$, being $C^n$ on $S$ as a map of charted spaces is equivalent to being $C^n$ on $S$ in the normed-space calculus over $k$. Both conditions are within $S$ at every point of $S$.

## Idea

With identity coordinates, both tests take place on the original subset of the vector space.
Taking $S=E$ gives the global equivalence: a map between normed spaces is $C^n$ in identity charts exactly when it is $C^n$ in the usual Fréchet sense.

## Statements

- [Chart and Fréchet regularity on a subset](chart-and-fr-chet-regularity-on-a-subset.md)
- [Regularity of a continuous linear map in identity charts](regularity-of-a-continuous-linear-map-in-identit.md)
- [Regularity of a finite-arity continuous alternating map](regularity-of-a-finite-arity-continuous-alternat.md)

## Background

- [Smooth map between manifolds](../smooth-map-between-manifolds/README.md)

## Sources

- Mathlib, [`contMDiffOn_iff_contDiffOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ContMDiff/NormedSpace.lean#L62 "contMDiffOn_iff_contDiffOn").
