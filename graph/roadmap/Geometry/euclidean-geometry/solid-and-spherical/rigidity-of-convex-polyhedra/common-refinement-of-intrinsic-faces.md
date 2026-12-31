# Common refinement under an intrinsic isometry

Let $P,P'\subseteq\mathbb{R}^3$ be convex polytopes with nonempty interior,
and set $S=\partial P$ and $S'=\partial P'$. Let $\varphi:S\to S'$ preserve
all intrinsic distances, measured by infima of lengths of paths on the
respective surfaces.

The common-refinement step in Alexandrov's uniqueness argument compares the
two-dimensional faces of $P'$ with the images under $\varphi$ of the
two-dimensional faces of $P$. The aim is to obtain matching polygonal
subdivisions for Cauchy–Alexandrov rigidity.
Neither surjectivity of $\varphi$ nor a correspondence of the original faces
is part of the hypothesis.

## Depends on

- [Convex polytope](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/convex-polytope.md): the two full-dimensional polytopes.
- [Underlying set of a convex polytope](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/to-set.md): the boundaries $S$ and $S'$.
- [Face of a convex polytope](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/is-face.md): the two face decompositions.
- [Affine dimension of a set](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/face-dim.md): the containing faces have dimension two.
- [Induced length distance](../../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist.md): the distance used in the hypothesis.
- [Cauchy–Alexandrov rigidity for polygonal subdivisions](cauchy-alexandrov-rigidity.md): the subdivision and matching conventions in its hypotheses, not its conclusion.

## Proof depends on

- [Distance preserving surface maps carry faces to intrinsic polygons](distance-preserving-surface-maps-carry-faces-to-intrinsic-polygons.md): transport the face polygons with their shortest segments and vertex-free interiors.
- [Sending a convex boundary to the unit sphere](convex-boundary-to-sphere.md): use sphere charts, compactness and connectedness for the boundaries.
- [Invariance of domain for charted spaces](../../../../Topology/general-topology/invariance-of-domain/invariance-of-domain-charted-space.md): obtain openness for the surjectivity step.

## Expansion

The outline calls for a common refinement. The following are goals for
constructing it using the given map:

1. Prove that $\varphi$ covers $S'$. Compare the intrinsic and subspace
   topologies on each boundary, prove injectivity and continuity, and show
   that the nonempty image is both open and closed.
2. Overlay the images of the two-dimensional faces of $P$ with the
   two-dimensional faces of $P'$. Construct finite subdivisions of $S$ and
   $S'$ into convex planar polygons refining the respective face decompositions.
   Separate two-dimensional intersections from contacts along segments or at
   points, and check that the edge cuts agree even for overlapping sides.
3. Prove that $\varphi$ induces bijections on the vertices, edges and polygons
   of these subdivisions, preserving incidence in both directions.
4. For each resulting polygon in a face of $P$, prove that the restriction of
   $\varphi$ to it extends to a Euclidean isometry from that face's plane to
   the plane of the face of $P'$ containing its image.

## Sources

- ATLAS, *Alexandrov's uniqueness theorem*, revision `bc6cf4c2cea9d33784f537ed21ea49f9606d23c7` (18 December 2026), proof outline on the common refinement and **Expansion**, with the following reference for the reduction.
- I. Pak, [*Lectures on Discrete and Polyhedral Geometry*](https://www.math.ucla.edu/~pak/geompol8.pdf), proof of Theorem 27.7, reduction to Theorem 27.6 (not read; unverified).
