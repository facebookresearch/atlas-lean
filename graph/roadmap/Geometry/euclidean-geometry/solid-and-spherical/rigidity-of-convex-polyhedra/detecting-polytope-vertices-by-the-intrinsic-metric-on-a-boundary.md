# Detecting polytope vertices by the intrinsic metric on a boundary

Let $P\subseteq\mathbb R^3$ be a convex polytope with nonempty interior and
let $S=\partial P$. For $x,y\in S$ let $d_S(x,y)$ be the infimum of the
Euclidean lengths of continuous paths in $S$ from $x$ to $y$. In either metric,
path length means the supremum over finite partitions of the sums of distances
between successive points of the path.

The distance $d_S$ is a finite metric inducing the Euclidean subspace topology
on $S$. Every continuous path on $S$ has the same length in both metrics,
including when the length is infinite. For each $x\in S$ there is $R>0$ such
that $d_S(x,y)=\|x-y\|$ whenever $y\in S$ and $\|x-y\| < R$. This equality
fixes one endpoint at $x$.

A facet is a closed two-dimensional face. Let $\theta(x)$ be the sum in radians
of the angles of the facet sectors at $x$. A facet contributes $2\pi$ at a
point in its relative interior, $\pi$ at a point in the relative interior of
one of its sides and its interior corner angle at a vertex. Call $x$ *flat*
when $\theta(x)=2\pi$.

For every sufficiently small $r>0$, the intrinsic circle

$$
C_S(x,r)=\{y\in S:d_S(x,y)=r\}
$$

is a simple closed curve of length $r\theta(x)$, measured once around it.
At a vertex $0 < \theta(x) < 2\pi$. At an interior point of an edge the two
incident half-discs together contribute $2\pi$.

The following conditions on $x$ are equivalent:

1. $x$ is not a vertex of $P$.
2. $x$ is flat.
3. For some $\rho>0$, the open $d_S$-ball of radius $\rho$ about $x$, with the
   distance restricted from all of $S$, is isometric to the open Euclidean
   disc of radius $\rho$ by a bijection sending $x$ to its center.

## Depends on

- [Convex polytope](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/convex-polytope.md) and [its underlying set](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/to-set.md)
- [Face of a convex polytope](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/is-face.md) and [affine dimension](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/face-dim.md), for edges and facets.
- [Interior relative to the affine span](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/relative-interior-and-boundary/interior-relative-to-the-affine-span.md)
- [The angle of three points](../../angles/euclidean-affine-spaces/unoriented-angles/angles-at-a-point/the-angle-of-three-points.md), for facet corners.
- [Induced length distance](../../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist.md)

## Proof depends on

- [Compactness of the convex hull of a finite set](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-hulls-of-finite-sets/convex-hull-of-finite-set-is-compact.md) and [a supporting plane at each boundary point](../../../convex-geometry/convex-geodesic-bending/supporting-plane-at-a-boundary-point.md), for the finite facet cover.
- [The length distance dominates the distance](../../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/edist-le-induced-length-edist.md), [the path upper bound](../../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist-le-e-variation-on.md) and [the length bound for a segment](../../../../Analysis/convex-analysis-and-variations/convex-cones-polars-and-convex-topology/convex-sets-and-normed-spaces-are-length-spaces/e-variation-on-segment-le.md), for radial distances and comparison of path lengths.
- [Triangle inequality for the induced length distance](../../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist-triangle.md)
- [Sending a convex boundary to the unit sphere](convex-boundary-to-sphere.md) and [path connectedness of positive-dimensional spheres](../../../../Topology/not-yet-classified/path-connected-space-sphere.md), for finiteness of the metric.
- [Strict separation of a point from a closed convex set](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/strict-separation-of-a-point-from-a-closed-convex-set.md), to cut off a vertex by a plane.
- [Three angles at a common vertex](../../angles/euclidean-affine-spaces/unoriented-angles/triangle-inequality-for-angles/three-angles-at-a-common-vertex.md), [equality in the angular triangle inequality](../../angles/euclidean-affine-spaces/unoriented-angles/triangle-inequality-for-angles/equality-in-the-angular-triangle-inequality.md) and [the angle sum of a triangle](../../triangle-geometry/sides-and-angles/triangle-angle-sums/interior-angle-sum.md), for the strict angle defect.
- [Length of a smooth curve from its derivative](../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/e-variation-on-icc-eq-of-real-integral-n.md), for the circular arcs.

## Sources

- ATLAS, *Alexandrov's uniqueness theorem*, revision `bc6cf4c2cea9d33784f537ed21ea49f9606d23c7` (18 December 2026), first item of **Expansion** (not read; unverified), with the following reference for the intrinsic metric and the proof.
- I. Pak, [*Lectures on Discrete and Polyhedral Geometry*](https://www.math.ucla.edu/~pak/geompol8.pdf), §27.5, proof of Theorem 27.7 (not read; unverified).

The local metric and vertex criterion are derived here.
