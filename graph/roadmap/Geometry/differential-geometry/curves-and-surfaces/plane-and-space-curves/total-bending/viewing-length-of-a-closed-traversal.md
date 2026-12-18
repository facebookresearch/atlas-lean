# Viewing length of a closed traversal

Let $c$ be a smooth regular periodic curve in $\mathbb R^3$, traversed over one period $[a,b]$ with $a<b$. For a point $o$ outside its trace, set $U(t)=(c(t)-o)/\|c(t)-o\|$. Then

$$L(U)\le\Phi(c),$$

where $L$ is spherical length along the traversal and $\Phi(c)$ is the integral of curvature against arclength over that period. The radial directions at the two ends agree, as do the forward unit tangents.

## Depends on

- [Bending along arcs and across joints](joints.md)
- [Angle metric on the unit sphere](../../../../euclidean-geometry/solid-and-spherical/spherical-geometry/spherical-metric-and-its-isometries/sphere-angle-metric-space.md)

## Proof depends on

- [Viewing length with endpoint angles](viewing-length-with-endpoint-angles.md)

## Expansion

Cancel the endpoint angles using periodicity. For the alternative route to Fenchel's bound, justify the choice of an interior point of a chord outside the trace. Exclude a collinear regular closed traversal, and test convexity of the trace by projecting a triangle of noncollinear positions to its plane. Use the [null image in higher dimension](../../../../../MeasureTheory/geometric-measure-theory/null-images-of-differentiable-maps/add-haar-image-eq-zero-of-finrank-lt-fin.md) of the projected path. Account for both trips between antipodal viewing directions, each of length at least $\pi$.

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), third printing, arXiv:2012.11814v7 (2025), §1D, p. 13, §2H, Observation 2.22, pp. 24–25, §3E, Theorem 3.11 and Exercise 3.13 with the following paragraph, pp. 31–32, and the semisolution on p. 188.
- T. Ekholm, B. White, and D. Wienholtz, [*Embeddedness of minimal surfaces with total boundary curvature at most $4\pi$*](https://arxiv.org/pdf/math/0405483v1), *Annals of Mathematics* 155 (2002), Theorem 1.1, pp. 213–214, for the closed projection bound.
