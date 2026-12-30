# Tangent-projected differentiation along a curve

Let $S\subset\mathbb R^3$ be a smooth embedded surface without boundary, so that near each point it is a smooth graph over an open subset of a plane in suitable Euclidean coordinates. For $p\in S$, write $T_pS$ for the linear plane parallel to the affine tangent plane at $p$. Let $P_p$ be the Euclidean orthogonal projection onto $T_pS$: project $p+v$ onto the affine tangent plane at $p$ and subtract $p$ to obtain $P_pv$. For a smooth curve $c:I\to S$ on a nonempty open interval $I\subset\mathbb R$, a smooth tangent field along $c$ is a smooth map $Y:I\to\mathbb R^3$ with $Y(t)\in T_{c(t)}S$ for every $t\in I$. Its tangent-projected derivative at $t$ is

$$
D_t^P Y=P_{c(t)}Y'(t),
$$

where $Y'(t)$ is the ordinary derivative in $\mathbb R^3$.

## Depends on

- [Affine tangent plane](../smooth-embedded-surface-patches/affine-tangent-plane.md)
- [The affine orthogonal projection map](../../../../euclidean-geometry/distances-and-projections/orthogonal-projections-onto-affine-subspaces/the-affine-orthogonal-projection-map.md)

## Proof depends on

None.

## Sources

- J. W. Robbin and D. A. Salamon, Introduction to Differential Geometry, ETH Zürich lecture notes, version dated 12 January 2011, §2.2.2, equation (2.12), pp. 89–90.
