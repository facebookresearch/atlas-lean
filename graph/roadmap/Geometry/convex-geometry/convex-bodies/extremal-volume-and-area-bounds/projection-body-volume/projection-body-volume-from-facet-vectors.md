# Projection-body volume from facet vectors

Let $K\subset\mathbb R^n$ be the convex hull of a finite set, with nonempty interior, where
$n\ge 2$ is an integer. Let $\mathcal F$ be its set of facets, the faces of dimension $n-1$.
For each $F\in\mathcal F$ put $v_F=A_F\nu_F$, where $A_F$ is its Euclidean $(n-1)$-volume
in its affine hull and $\nu_F$ its outward unit normal.

For unit $u$ let $b_K(u)$ be the Euclidean $(n-1)$-volume of the orthogonal projection of $K$
onto $u^\perp$. The body $\Pi K$ cut out by $\langle u,x\rangle\le b_K(u)$ for all such $u$
is a Minkowski sum of closed segments, with $n$-dimensional Lebesgue volume given by

$$
\Pi K=\sum_{F\in\mathcal F}[-v_F/2,v_F/2],\qquad
|\Pi K|=\sum_{I\subseteq\mathcal F,\ |I|=n}
\bigl|\det(v_F:F\in I)\bigr|.
$$

The determinant uses the indicated vectors as columns in any order. Parallel facets count separately.

## Depends on

- [Euclidean brightness and the projection body](shadow-measures-and-the-projection-body.md)
- [Faces of a convex polytope](../../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces.md) and [their dimensions](../../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/dim.md)
- [Finiteness of the face set](../../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces-finite.md)
- Induced volume on affine hyperplanes, outward normals, Minkowski addition and determinants.

## Proof depends on

- Cauchy's projection formula for polytopes.
- Additivity of support functions under Minkowski addition and [strict separation from a closed convex set](../../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/strict-separation-of-a-point-from-a-closed-convex-set.md).
- Fubini's theorem for line sections and the volume formula for a sum of segments, including nonspanning families.

## Expansion

- The facet formula for brightness.
- The representation of $\Pi K$ as a sum of segments.
- The determinant formula for the volume of a sum of segments.

## Sources

The result is derived here.
