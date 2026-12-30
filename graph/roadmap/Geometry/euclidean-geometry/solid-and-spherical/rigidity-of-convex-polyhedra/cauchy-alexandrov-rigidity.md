# Cauchy–Alexandrov rigidity for polygonal subdivisions

Let $S$ and $S'$ be the boundaries of two convex polytopes in $\mathbb{R}^3$
with nonempty interior. Give each surface a finite subdivision into convex
polygons. That is, the closed planar polygons cover the surface, each lies in
a two-dimensional face, and their relative interiors are disjoint. Their
sides are split into nondegenerate segments, the subdivision edges.
The endpoints, including all polygon corners, are the subdivision vertices.
Distinct edges meet only at common endpoints, and two distinct polygons
intersect in a union of common edges and common vertices, possibly empty.
A polygon here is the convex hull of finitely many points in its plane and
has nonempty interior in that plane.

Suppose the subdivisions have bijections of vertices, edges and polygons that
preserve incidence in both directions. For each polygon suppose there is a
Euclidean isometry from its plane to that of its partner taking the polygon
onto its partner and each of its subdivision vertices to the specified vertex.

Then some isometry $g$ of $\mathbb{R}^3$ satisfies $g(S)=S'$.

## Depends on

- [Convex polytope](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/convex-polytope.md): the two solids.
- [Underlying set of a convex polytope](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/to-set.md): take its boundary in three-space.
- [Face of a convex polytope](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/is-face.md): an original face may contain several polygons.
- [Affine dimension of a set](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/face-dim.md): the original faces used for the subdivision have dimension two.
- [Convex polygons](../../../convex-geometry/combinatorial-convexity/fair-partitions-of-convex-polygons/is-convex-polygon.md): identify each polygon's plane isometrically with $\mathbb{R}^2$.
- [Rigid motions](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/isom.md): congruence in the planes and in the ambient space.

## Proof depends on

- [Sign counting lemma for plane graphs](sign-counting-lemma.md): use it once the nonzero dihedral-angle comparisons have been organised in a simple plane graph satisfying the local sign bound.
- [Cauchy's rigidity theorem](cauchy-rigidity-theorem.md): apply it to the original faces only after recovering their correspondence.

## Expansion

Specify the subdivision and its incidence maps. Adapt the local sign argument
for [vertices of the original polytopes](vertex-sign-changes-lemma.md) to
allow cuts inside faces. Treat flat subdivision points separately: in
particular, handle a fold continuing through a point with just two nonzero
labels rather than assuming four sign changes there. Justify any suppression
of such points and establish simplicity and a straight-line plane drawing
with the required cyclic orders before counting signs. Finally, justify that
removing the cuts between coplanar pieces on both sides gives matching,
congruent original faces.

## Sources

- ATLAS, *Alexandrov's uniqueness theorem*, revision `bc6cf4c2cea9d33784f537ed21ea49f9606d23c7` (18 December 2026), second item of **Expansion** and the reference there to the subdivided-surface theorem.
- I. Pak, [*Lectures on Discrete and Polyhedral Geometry*](https://www.math.ucla.edu/~pak/geompol8.pdf), Theorem 27.6 (not read; unverified).
