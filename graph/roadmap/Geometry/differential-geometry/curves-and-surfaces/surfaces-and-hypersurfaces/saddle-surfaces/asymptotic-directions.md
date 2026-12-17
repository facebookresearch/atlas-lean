# Tangent-plane sections and asymptotic directions

In a sufficiently small neighbourhood of an interior point of negative Gaussian curvature, the tangent plane cuts the surface in two smooth arcs that cross transversely. Their tangent lines are the two directions of zero normal curvature, not the principal directions.

## Expansion

- A smooth surface in Euclidean three-space is saddle when $K\le 0$ everywhere and strictly saddle when $K<0$ everywhere. At a negative-curvature point, the [principal curvatures have opposite signs](negative-curvature-principal-signs.md) for either local unit normal.
- Show that the quadratic form associated with the scalar second fundamental form at a point with $K<0$ vanishes on exactly two distinct tangent lines. These are the [asymptotic directions](asymptotic-direction.md).
- If every point lies on a whole straight line contained in the surface, then $K\le 0$ everywhere: a straight line parametrized at constant speed has zero acceleration and supplies an asymptotic direction. This requires neither a second ruling nor a global graph.
- At an interior point with $K<0$, identify the normal height over the tangent plane as having a nondegenerate critical point of index one. Use this to obtain two smooth zero-level arcs with linearly independent tangents and identify their tangent lines with the two null lines, not the principal lines. The separate [two-sided contact lemma](two-sided-tangent-plane-contact.md) gives points in both half-spaces in every neighborhood. On the graph $z=xy$, subtracting the affine tangent height at $(a,b,ab)$ gives $(x-a)(y-b)$, so the global section is exactly the pair of straight rulings through the point.
- On $z=x^2-y^2$, the origin has $K=-4$ and the tangent-plane section consists of the two diagonals. At $K=0$, the two-arc conclusion need not hold: at the origin, $z=x^3-3xy^2$ meets its tangent plane in three distinct lines, while $z=(x^2+y^2)^2$ meets it only at the origin.
- The restriction of a smooth ambient convex function to the interior of a strictly saddle surface has no strict local maximum. A nonzero gradient at a restricted maximum would give a supporting tangent plane, contrary to two-sided contact. A zero gradient gives an ambient minimum instead. A constant function shows why non-strict local maxima cannot be excluded.
- Let a regular closed [asymptotic curve](asymptotic-curve.md) on a smooth height graph project to a simple closed plane curve, and suppose $K<0$ in a neighborhood of the lifted curve. Show that the enclosed closed planar region is not star-shaped: no point of the region can be joined to every point of the region by segments lying entirely in it.

## Depends on


- [Second fundamental form on tangent vectors to a regular level](../curvature-of-hypersurfaces/curvature-of-regular-level-sets/level-set-second-fundamental-form.md)
- [A whole straight line in the graph case](../../../../affine-and-projective-geometry/doubly-ruled-surfaces/line-in-graph.md)
- [Affine tangent plane](../smooth-embedded-surface-patches/affine-tangent-plane.md)
- [Surface bending seen by curves with one tangent](../curvature-of-hypersurfaces/normal-sections.md)
- [Asymptotic direction at a surface point](asymptotic-direction.md)

## Proof depends on


- [Morse normal form at a nondegenerate critical point](../../../differentiable-manifolds/differential-topology/morse-theory/morse-lemma.md)
- [The tangent affine minorant of a differentiable convex function](../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md)
- [Principal curvatures have opposite signs at negative Gaussian curvature](negative-curvature-principal-signs.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?*, v7](https://arxiv.org/pdf/2012.11814v7), §§13A–B, pp. 110–111, exercises 13.2–13.5 and hints p. 198. The maximum assertion uses the strict form of exercise 13.3.
- F. Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), 2025–26, §8.4.2, pp. 333–335 (hyperbolic and degenerate contact); 2023 final, problem III, p. 374 and pp. 412–413 (tangent planes and rulings on $z=xy$).
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), 12 January 2011, §4.3.4, exercise 4.36 and figure 4.1, pp. 188–189.
