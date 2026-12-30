# Facets of the coordinate simplex

Let $n\ge 2$ be an integer, let $e_1,\ldots,e_n$ be the coordinate unit vectors in
$\mathbb R^n$ and put $\Delta_n=\operatorname{conv}\{0,e_1,\ldots,e_n\}$. Then

$$
\Delta_n=\left\{x\in\mathbb R^n:x_i\ge 0\ (1\le i\le n),\quad
\sum_{i=1}^n x_i\le 1\right\}.
$$

Its facets, the faces of dimension $n-1$, are exactly the following $n+1$ distinct sets:

- Opposite $0$ is $F_0=\{x\in\Delta_n:\sum_{i=1}^n x_i=1\}=\operatorname{conv}\{e_1,\ldots,e_n\}$.
- Opposite $e_i$ for $1\le i\le n$ is $F_i=\{x\in\Delta_n:x_i=0\}$, the convex hull of $0$ and all $e_j$ with $j\ne i$.

## Depends on

- [Faces of a convex polytope](../../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces.md) and [their dimensions](../../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/dim.md)
- Convex hulls of finite sets and the standard orthonormal basis.

## Proof depends on

- [Coordinate inequalities for the solid simplex](../ehrhart-volume-inequality/mem-solid-simplex-iff.md), with $x_i$ the weight of $e_i$ and $1-\sum_i x_i$ the weight of $0$.
- [Faces cut out by a functional](../../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/is-exposed-convex-hull-of-forall-le.md), for the coordinate sum and the functions $x\mapsto -x_i$.
- [A face is the convex hull of the vertices it contains](../../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/eq-convex-hull-inter-of-mem-faces.md), to exclude any other facets.

## Sources

The result is derived here.
