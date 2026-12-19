# Viewing length of a closed traversal

Let $c$ be a smooth regular periodic curve in $\mathbb R^3$, traversed over one period $[a,b]$ with $a<b$. For a point $o$ outside its trace, set $U(t)=(c(t)-o)/\|c(t)-o\|$. Then

$$L(U)\le\Phi(c),$$

where $L(U)=\int_a^b\|U'(t)\|\,dt$ is Euclidean arc length with multiplicity along the traversal, and $\Phi(c)$ is the integral of curvature against arclength over that period. The radial directions at the two ends agree, as do the forward unit tangents.

## Depends on

- [Bending along arcs and across joints](joints.md)
- [Length of a $C^1$ curve](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Proof depends on

- [Unit-speed parametrisation of a regular space curve](../regular-curve-unit-speed-parametrisation.md)
- [The angle from the normalised inner product](../../../../euclidean-geometry/angles/euclidean-affine-spaces/unoriented-angles/angles-between-vectors/the-angle-from-the-normalised-inner-product.md)
- [Radial angle change away from tangencies](radial-angle-away-from-tangencies.md)
- [Derivative of the norm along a curve](../../../../../Analysis/hilbert-spaces/derivatives-of-the-norm/norm-3.md)
- [Bounding the angle between two vectors via a third](../../../../euclidean-geometry/angles/euclidean-affine-spaces/unoriented-angles/triangle-inequality-for-angles/bounding-the-angle-between-two-vectors-via-a-third.md)
- [Angle le mul norm sub](../../../../euclidean-geometry/solid-and-spherical/spherical-geometry/spherical-metric-and-its-isometries/angle-le-mul-norm-sub.md)
- [Absolute continuity of a Lipschitz map on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-of-a-lipschitz-map-on-an-interval.md)
- [Almost everywhere differentiability within a set](../../../../../Analysis/real-functions/multivariable-calculus/almost-everywhere-differentiability-within-a-set.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Sphere Angle Metric Space](../../../../euclidean-geometry/solid-and-spherical/spherical-geometry/spherical-metric-and-its-isometries/sphere-angle-metric-space.md)

## Expansion

- Use increasing arclength. For the angle between $U$ and the unit tangent, justify the Lipschitz bound and apply almost-everywhere differentiability, including the treatment of radial tangencies. Integrate the differential estimate over a period and use the equal endpoint angles.
- For the alternative route to Fenchel's bound, justify the choice of an interior point of a chord outside the trace. Exclude a collinear regular closed traversal, and test convexity of the trace by projecting a triangle of noncollinear positions to its plane. Use the [Images in higher dimension](../../../../../MeasureTheory/geometric-measure-theory/null-images-of-differentiable-maps/add-haar-image-eq-zero-of-finrank-lt-fin.md) of the projected path. Account for both trips between antipodal viewing directions, each of length at least $\pi$.

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), third printing, arXiv:2012.11814v7 (2025), §1D, p. 13, Proposition 2.11, pp. 19–20, §2H, Observation 2.22, pp. 24–25, §3E, Theorem 3.11 and Exercise 3.13 with the following paragraph, pp. 31–32, and the semisolution on p. 188.
- T. Ekholm, B. White, and D. Wienholtz, [*Embeddedness of minimal surfaces with total boundary curvature at most $4\pi$*](https://arxiv.org/pdf/math/0405483v1), *Annals of Mathematics* 155 (2002), Theorem 1.1, pp. 213–214, for the closed projection bound.
