# Outward area vectors of the coordinate simplex

For an integer $n\ge 2$ put $\Delta_n=\operatorname{conv}\{0,e_1,\ldots,e_n\}$ in $\mathbb R^n$,
where $e_i$ are the coordinate unit vectors. Write $\mathbf 1=\sum_{i=1}^n e_i$. Let $F_0$
be the facet opposite $0$ and $F_i$ the facet opposite $e_i$ for $1\le i\le n$.

For each facet $F$ let $A_F$ be its Euclidean $(n-1)$-volume in its affine hull, let
$\nu_F$ be its outward unit normal and put $v_F=A_F\nu_F$. At the coordinate facets,

$$
A_{F_i}=\frac{1}{(n-1)!},\qquad \nu_{F_i}=-e_i,\qquad v_{F_i}=-\frac{e_i}{(n-1)!}
\quad(1\le i\le n).
$$

At the facet opposite the origin,

$$
A_{F_0}=\frac{\sqrt n}{(n-1)!},\qquad \nu_{F_0}=\frac{\mathbf 1}{\sqrt n},\qquad
v_{F_0}=\frac{\mathbf 1}{(n-1)!}.
$$

## Depends on

- [Facets of the coordinate simplex](coordinate-simplex-facets.md)
- [Volume in orthonormal coordinates](../../../../euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/transporting-volume-to-an-affine-space.md) on each facet hyperplane.

## Proof depends on

- [Volume of a simplex as a determinant](../../../../euclidean-geometry/area-and-volume/simplex-volumes-and-cayley-menger/simplex-volume-determinant.md), for the volume of $\Delta_n$.
- [The recursive definition of simplex volume](../../../../euclidean-geometry/area-and-volume/volumes-of-simplices/recursive-simplex-volume.md), with the vertex opposite the chosen facet listed first.
- [Lebesgue measure of a full-dimensional simplex](../../../../euclidean-geometry/area-and-volume/measure-of-a-solid-simplex/full-dimensional-simplex-volume.md), applied in the ambient space and in orthonormal coordinates on the affine hull of each facet.

## Sources

The result is derived here.
