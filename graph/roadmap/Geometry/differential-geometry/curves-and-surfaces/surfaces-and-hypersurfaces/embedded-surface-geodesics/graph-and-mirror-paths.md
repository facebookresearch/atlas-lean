# Paths on graphs and in mirrors

On a surface given by a height function, the horizontal projection of a freely moving particle need not be a straight line. Its acceleration follows from two scalar orthogonality tests. A different simplification occurs in a mirror plane: if symmetry fixes the starting point and velocity of a geodesic, it fixes the path, for as long as that solution exists.

## Expansion

- A straight segment contained in a smooth surface is geodesic when traversed at constant speed. Conversely, a unit-speed geodesic whose acceleration has zero normal component everywhere is a straight segment: its tangential acceleration already vanishes, so its velocity is constant.
- An ambient reflection that preserves the surface takes affine geodesics to affine geodesics. If the initial point lies in the mirror plane and the initial velocity is parallel to it, reflection preserves both initial data. Uniqueness for the smooth graph equation therefore fixes the entire geodesic on its interval of definition.
- At a transverse intersection of a surface with its mirror plane, the local intersection is a smooth arc. The geodesic shot along its unit tangent stays in the plane; its unit speed and initial direction identify it with the arclength traversal of the arc. This argument singles out no curve at an isolated fixed point or within a planar patch fixed pointwise. On $z=x^2+2y^2$, the section $y=0$ is geodesic in arclength, but the parametrization $t\mapsto(t,0,t^2)$ fails the affine acceleration test at every $t\ne0$.
- If two shortest arcs contain distinct points $p,q$, their subarcs between $p$ and $q$ coincide unless $p,q$ are the endpoints of both arcs. The two subarcs have equal length and can be exchanged without losing minimality. If a nontrivial tail remains on either end of either arc, the original and the exchanged arclength minimizers agree along that tail. Smoothness gives the same velocity at the join, and initial-value uniqueness forces the subarcs to agree. This does not assert uniqueness of a shortest path from its endpoints alone.
- A shortest path on a mirror-symmetric surface cannot change sides of the mirror at two interior crossings. Reflecting the intervening excursion preserves length and endpoints, producing a second shortest path that agrees with the first before the excursion but differs on it. In arclength the two traversals are smooth geodesics, so their agreement before the excursion contradicts initial-value uniqueness. Merely touching the mirror is not a change of side.

## Depends on

- [The ambient acceleration test](tangent-acceleration.md)
- [Regularity of shortest subarcs](energy-and-short-arcs.md)

## Proof depends on


- [Smooth implicit graph in tangent-normal coordinates](../../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md) (take the third orthonormal axis normal to the smooth surface; a smooth defining equation then has nonzero vertical derivative. The implicit graph is smooth by the derivative formula, or by the $C^k$ theorem for every $k$.)
- [Integral Grönwall estimate](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md) (local uniqueness for the graph system in position and velocity)
- [Picard solutions for a Lipschitz right-hand side](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-iterates-converge.md) (cut off the smooth graph system outside a smaller coordinate neighbourhood and restrict to short times)
- [The geodesic equation on a height graph](height-graph-geodesic-equation.md)
- [The affine isometry reflecting in a subspace](../../../../euclidean-geometry/distances-and-projections/reflections-in-affine-subspaces/the-affine-isometry-reflecting-in-a-subspace.md), for the linear part of the mirror reflection.
- [Fixed points of an affine reflection](../../../../euclidean-geometry/distances-and-projections/reflections-in-affine-subspaces/fixed-points-of-an-affine-reflection.md), for the initial point in the mirror plane.
- [Fixed vectors of an orthogonal reflection](../../../../../Analysis/hilbert-spaces/orthogonal-reflections/fixed-vectors-of-an-orthogonal-reflection.md), for the initial velocity parallel to the plane.

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §§15A–B, Exercises 15.4–15.5, Proposition 15.6 (initial-value uniqueness) and Lemma 15.7, pp. 123–126; §15E, Exercises 15.15–15.16, p. 130; hints p. 200.
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*, 12 January 2011](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), §2.3, Corollary 2.21, pp. 96–97, for the chart equation before specialising to a graph; §2.4.1, p. 104, for the acceleration decomposition.
