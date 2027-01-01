# Distance preserving surface maps carry faces to intrinsic polygons

Let $P,P'\subseteq\mathbb R^3$ be convex polytopes with nonempty interior.
On $S=\partial P$ and $S'=\partial P'$ use the intrinsic distances $d_S,d_{S'}$
defined as infima of Euclidean lengths of paths on the respective surfaces.
Suppose $\varphi:S\to S'$ satisfies

$$
d_{S'}(\varphi(x),\varphi(y))=d_S(x,y)\qquad(x,y\in S).
$$

No surjectivity or correspondence of faces is assumed. Then $\varphi$ is onto
and is a homeomorphism in the subspace topologies. It carries flat points onto
flat points and vertices onto vertices. Here a point is flat if the incident
facet sectors have total angle $2\pi$. Both $\varphi$ and its inverse preserve
path lengths and shortest paths. A path is shortest if its length equals the
intrinsic distance between its endpoints.

For each closed two-dimensional face $F$ of $P$, the restriction of $\varphi$
to $F$ gives an isometric copy of the convex planar polygon $F$ in $S'$:

$$
d_{S'}(\varphi(x),\varphi(y))=\|x-y\|\qquad(x,y\in F).
$$

For $x,y\in F$ the image of the segment $[x,y]$ is the unique shortest path
trace between $\varphi(x)$ and $\varphi(y)$ on all of $S'$. Uniqueness is of
the set of points traversed, not the parametrization. No vertex of $P'$ lies
in $\varphi(\operatorname{relint}F)$, where the relative interior is taken in
the plane of $F$.

The distance on the left is measured on the target surface, not along a chord
of $P'$. The intrinsic polygon statement does not require the image to lie in
one target facet.

## Depends on

- [Convex polytope](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/convex-polytope.md) and [its underlying set](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/to-set.md)
- [Face of a convex polytope](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/is-face.md) and [affine dimension](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/face-dim.md)
- [Interior relative to the affine span](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/relative-interior-and-boundary/interior-relative-to-the-affine-span.md)
- [Induced length distance](../../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist.md) and [exact preservation of distances](../../../../Topology/metric-spaces/isometries-of-extended-pseudometric-spaces/exact-preservation-of-extended-distances.md)

## Proof depends on

- [Detecting polytope vertices by the intrinsic metric on a boundary](detecting-polytope-vertices-by-the-intrinsic-metric-on-a-boundary.md), for the topology comparison, equality of path lengths and flat disc criterion.
- [Continuity of isometries](../../../../Topology/metric-spaces/isometries-of-extended-pseudometric-spaces/continuity-of-isometries.md)
- [Sending a convex boundary to the unit sphere](convex-boundary-to-sphere.md) and [sphere charts](../../../differential-geometry/differentiable-manifolds/standard-examples/spheres-as-smooth-manifolds/the-unit-sphere-is-an-analytic-manifold.md), for the surface topology.
- [Invariance of domain for charted spaces](../../../../Topology/general-topology/invariance-of-domain/invariance-of-domain-charted-space.md), for openness in the [mapping lemma for proper injections](surjectivity-of-proper-injections.md).
- [The length distance dominates the distance](../../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/edist-le-induced-length-edist.md), [the path upper bound](../../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist-le-e-variation-on.md) and [the length bound for a segment](../../../../Analysis/convex-analysis-and-variations/convex-cones-polars-and-convex-topology/convex-sets-and-normed-spaces-are-length-spaces/e-variation-on-segment-le.md), for distances in a face.
- [The cosine rule](../../triangle-geometry/sides-and-angles/sine-and-cosine-rules-for-triangles/cosine-rule.md) and [straight angles and strict betweenness](../../angles/euclidean-affine-spaces/unoriented-angles/angles-at-a-point/straight-angles-characterise-strict-betweenness.md), for uniqueness of the shortest trace.

## Sources

- ATLAS, *Alexandrov's uniqueness theorem*, revision `bc6cf4c2cea9d33784f537ed21ea49f9606d23c7` (18 December 2026), first item of **Expansion** (not read; unverified), with the following reference for the intrinsic metric and the proof.
- I. Pak, [*Lectures on Discrete and Polyhedral Geometry*](https://www.math.ucla.edu/~pak/geompol8.pdf), §27.5, proof of Theorem 27.7 (not read; unverified).

The assertion about the given surface map is derived here.
