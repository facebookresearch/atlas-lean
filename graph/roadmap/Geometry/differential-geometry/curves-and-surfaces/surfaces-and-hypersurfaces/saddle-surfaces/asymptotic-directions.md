# Tangent-plane sections and asymptotic directions

In a sufficiently small neighbourhood of an interior point of negative Gaussian curvature, the tangent plane cuts the surface in two smooth arcs that cross transversely. Their tangent lines are the two directions of zero normal curvature, not the principal directions.

## Expansion

- A smooth surface in Euclidean three-space is saddle if its Gaussian curvature $K$ is everywhere nonpositive, and strictly saddle if $K$ is everywhere negative. At a negative-curvature point the two principal curvatures have opposite signs, whichever local unit normal is used.
- An asymptotic direction is a tangent line on which the scalar second fundamental form vanishes on the diagonal. A regular curve is asymptotic when each of its tangent lines is asymptotic. At $K<0$ there are exactly two such lines.
- If through every point of a smooth surface there passes a whole straight line contained in it, the surface is saddle: each ruling has zero acceleration and supplies a null direction. Neither a second ruling nor a global graph is required.
- At an interior point with $K<0$, normal height over the tangent plane has a nondegenerate critical point of index one. Locally its zero set consists of two smooth arcs crossing transversely, tangent to the two null lines. The surface visits both sides of the plane in every neighbourhood of the point. On $z=xy$ this section can be read globally: subtracting the affine tangent height at $(a,b,ab)$ leaves $(x-a)(y-b)$, so the two branches are precisely the two straight rulings through the point.
- For $z=x^2-y^2$ the origin has $K=-4$ and its tangent-plane section is the pair of diagonals. At a point with $K=0$ no such two-arc conclusion follows: at the origin $z=x^3-3xy^2$ cuts its tangent plane in three distinct lines, whereas $z=(x^2+y^2)^2$ touches it only at the origin.
- A smooth convex function on the ambient space has no **strict** local maximum on the interior of a strictly saddle surface. Strictness matters here: a constant convex function has non-strict local maxima. A nonzero gradient at a restricted maximum would give a supporting tangent plane; a zero gradient of the convex function gives an ambient minimum instead.
- Let a regular closed asymptotic curve on a smooth height graph project to a simple closed plane curve. If $K<0$ along a neighbourhood of the lifted curve, the closed region enclosed by the projection is not star-shaped: no point of it sees all of it by segments contained in the region.

## Depends on

- [Second fundamental form on tangent vectors to a regular level](../curvature-of-hypersurfaces/curvature-of-regular-level-sets/level-set-second-fundamental-form.md)
- [A whole straight line in the graph case](../../../../affine-and-projective-geometry/doubly-ruled-surfaces/line-in-graph.md)

## Proof depends on

- [Morse normal form at a nondegenerate critical point](../../../differentiable-manifolds/differential-topology/morse-theory/morse-lemma.md)
- [The tangent affine minorant of a differentiable convex function](../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?*, v7](https://arxiv.org/pdf/2012.11814v7), §§13A–B, pp. 110–111, exercises 13.2–13.5 and hints p. 198. The maximum assertion uses the strict form of exercise 13.3.
- F. Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), 2025–26, §8.4.2, pp. 333–335 (hyperbolic and degenerate contact); 2023 final, problem III, p. 374 and pp. 412–413 (tangent planes and rulings on $z=xy$).
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), 12 January 2011, §4.3.4, exercise 4.36 and figure 4.1, pp. 188–189.
