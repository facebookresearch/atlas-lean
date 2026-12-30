# Intrinsic images of faces of a convex polytope

Let $P,P'\subseteq\mathbb{R}^3$ be convex polytopes with nonempty interior,
with boundaries $S,S'$ respectively. Write $d_S,d_{S'}$ for their intrinsic
distances: take the infimum of the lengths of paths on the respective
boundary. Suppose $\varphi:S\to S'$ preserves these distances for all pairs
of points.

Call a point *flat* if the angles of the incident face sectors there sum to
$2\pi$. Points in the relative interiors of two-dimensional faces and of edges
are flat. The map $\varphi$ takes flat points to flat points and shortest paths
to shortest paths, where a shortest path has length equal to the intrinsic
distance between its endpoints.

In particular, for every two-dimensional face $F$ of $P$, the image
$\varphi(F)$ is a convex polygon in the intrinsic metric: for $x,y\in F$,

$$
d_{S'}(\varphi(x),\varphi(y))=\|x-y\|.
$$

No vertex of $P'$ lies in $\varphi(\operatorname{relint} F)$, the image of
the interior of $F$ in its plane. The distance on the left is measured on
$S'$, not along a chord of $P'$.

## Depends on

- [Convex polytope](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/convex-polytope.md): the two polytopes and their vertices.
- [Underlying set of a convex polytope](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/to-set.md): the sets whose boundaries carry the metrics.
- [Face of a convex polytope](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/is-face.md): the incident faces at a point.
- [Affine dimension of a set](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/face-dim.md): edges and facets have dimensions one and two respectively.
- [Induced length distance](../../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist.md): paths use Euclidean lengths on each boundary.

## Proof depends on

- [The length distance dominates the distance](../../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/edist-le-induced-length-edist.md): the chord gives the lower bound on a face.
- [The length distance is at most the length of any path](../../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist-le-e-variation-on.md): use the segment in the face for the reverse bound.
- [Length bound for a straight segment](../../../../Analysis/convex-analysis-and-variations/convex-cones-polars-and-convex-topology/convex-sets-and-normed-spaces-are-length-spaces/e-variation-on-segment-le.md): bound the segment's length by the distance between its endpoints.
- [Sending a convex boundary to the unit sphere](convex-boundary-to-sphere.md): obtain surface charts in the subspace topology.
- [Invariance of domain for charted spaces](../../../../Topology/general-topology/invariance-of-domain/invariance-of-domain-charted-space.md): for openness of the map between surfaces, once continuity and injectivity are established.

## Expansion

Separate the metric and local geometry arguments. Compare the intrinsic and
subspace topologies using the finitely many incident faces, and compare path
lengths in the two metrics. Describe small neighbourhoods by gluing the face
sectors, including the two half-discs at an interior point of an edge. Prove
that the flat points are exactly those with Euclidean disc neighbourhoods in
the intrinsic metric, distinguishing the strictly smaller total angle at a
vertex. Justify preservation of such neighbourhoods without assuming that the
map is onto.

## Sources

- ATLAS, *Alexandrov's uniqueness theorem*, revision `bc6cf4c2cea9d33784f537ed21ea49f9606d23c7` (18 December 2026), first item of **Expansion**, with the following reference for the intrinsic metric and the proof.
- I. Pak, [*Lectures on Discrete and Polyhedral Geometry*](https://www.math.ucla.edu/~pak/geompol8.pdf), §27.5, proof of Theorem 27.7 (not read; unverified).
