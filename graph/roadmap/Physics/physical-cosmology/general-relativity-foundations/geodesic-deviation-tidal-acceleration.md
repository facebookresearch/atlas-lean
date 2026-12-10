# Geodesic deviation as tidal acceleration

The separation field of a smooth family of freely falling timelike observers obeys the Jacobi equation. A freely falling coordinate system can remove connection coefficients at one event, but not the curvature measured by relative acceleration.

Let $F(s,t)$ be a smooth variation in a Lorentzian spacetime of signature $(-,+,+,+)$ such that $t\mapsto F(s,t)$ is a unit-speed timelike geodesic for each $s$. Along the reference geodesic set $U=\partial_t F(0,t)$ and $J=\partial_s F(0,t)$. With $R(X,Y)Z=\nabla_X\nabla_YZ-\nabla_Y\nabla_XZ-\nabla_{[X,Y]}Z$, the relative acceleration satisfies

$$
\nabla_U\nabla_U J=R(U,J)U=-R(J,U)U.
$$

For $J$ parallel to $U$ the curvature term vanishes by antisymmetry. It is the action of curvature on separation fields, not a coordinate-dependent acceleration of one observer, that this statement relates to tides.

## Depends on

- [Proper time and freely falling test particles](geodesic-motion-proper-time.md).

## Proof depends on

- [Proper time and freely falling test particles](geodesic-motion-proper-time.md), in particular the geodesic equation for each observer.

## Expansion

Use the pullback connection along the two-parameter map; torsion-freeness interchanges derivatives of the variation vectors. Commute the two covariant derivatives using the stated curvature convention and use the geodesic equation on the whole family before restricting to the reference curve. The [positive-definite Jacobi equation](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/covariant-derivatives-along-curves-jacobi-fields/satisfies-jacobi-equation.md) is related background, not a theorem about timelike curves.

## Sources

- David Tong, *General Relativity*, [chapter 3](https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S3.html), University of Cambridge lecture notes, §3.3.4, Eq. (3.128) ($\nabla_X\nabla_X S = R(X, S)X$), with the curvature convention (3.106) of §3.2.2.
- Leonard Susskind and André Cabannes, [*General Relativity: The Theoretical Minimum*](https://www.hachettebookgroup.com/titles/leonard-susskind/general-relativity/9781541601789/), Basic Books, 2023.
