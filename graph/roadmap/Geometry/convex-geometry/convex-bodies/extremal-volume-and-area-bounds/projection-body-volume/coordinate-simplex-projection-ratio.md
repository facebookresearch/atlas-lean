# Projection volume of the coordinate simplex

For every integer $n\ge 2$ let $\Delta_n=\operatorname{conv}\{0,e_1,\ldots,e_n\}$, where
$e_1,\ldots,e_n$ are the coordinate unit vectors in $\mathbb R^n$. For a convex body $K$ let
$\Pi K$ be the intersection of the half-spaces $\langle u,x\rangle\le b_K(u)$ over all unit
vectors $u$, where $b_K(u)$ is the induced Euclidean $(n-1)$-volume of the orthogonal shadow
of $K$ on $u^\perp$. Write $R(K)=|\Pi K|/|K|^{n-1}$, using $n$-dimensional Lebesgue volume.

Then $\Delta_n$ is a convex body and

$$
R(\Delta_n)=\frac{(n+1)n^n}{n!}.
$$

## Depends on

- [Convex bodies in Euclidean space](../../../../discrete-geometry/packings-and-coverings/coverings-of-bodies-and-spaces/hadwiger-covering-and-illumination-problem/is-convex-body.md)
- [Euclidean brightness and the projection body](shadow-measures-and-the-projection-body.md)
- Convex hulls of finite sets and the standard orthonormal basis.

## Proof depends on

- [Facets of the coordinate simplex](coordinate-simplex-facets.md), including the inequalities used to check compactness and nonempty interior.
- [Outward area vectors of the coordinate simplex](coordinate-simplex-area-vectors.md)
- [Projection-body volume from facet vectors](projection-body-volume-from-facet-vectors.md), for the sum over all choices of $n$ facets.
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for the determinants of the selected columns.
- [Volume of a simplex as a determinant](../../../../euclidean-geometry/area-and-volume/simplex-volumes-and-cayley-menger/simplex-volume-determinant.md), for $|\Delta_n|$.

## Sources

The result is derived here.
