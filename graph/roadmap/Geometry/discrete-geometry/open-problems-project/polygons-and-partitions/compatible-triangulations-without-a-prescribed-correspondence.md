# Compatible triangulations without a prescribed correspondence

**Question as posed (TOPP 38).** Let $P$ and $Q$ be two sets of $n \ge 3$ points in the plane, with no three points collinear within either set. Suppose their convex hulls have the same number of vertices. Must there exist straight-line triangulations of $P$ and $Q$ with isomorphic face lattices?

Each triangulation uses exactly the points of its own set as vertices and covers that set's convex hull; no Steiner points are allowed. In TOPP's face-lattice convention, the bijection $P \to Q$ sends the vertex triples of the triangular faces actually present in the first triangulation onto exactly those in the second. The comparison does not include empty triangles that are not faces. Every edge and vertex in these triangulations belongs to a triangular face, so matching the triangles in both directions also matches their edges, vertices, and inclusions. The bijection is chosen together with the two triangulations, not prescribed in advance. There is no separate requirement to preserve clockwise order.

## Depends on

- [Sets with no three collinear points](../../part-01/convex-and-general-position-of-point-sets/non-trilinear.md)
- [Convex hull of a finite planar point set](../../../../ComputerScience/computational-geometry/convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)
- [Straight-line triangulation of a planar point set (first paragraph only, without the Delaunay condition)](../../../../ComputerScience/computational-geometry/delaunay-triangulations/delaunay-triangulation.md)

## Proof depends on

The question does not assume an answer.

## Status

Open as of 2026-12-12: TOPP Problem 38 (entry revision of 1 January 2002, read 2026-12-12) lists the question as open and records the conjecture of Aichholzer, Aurenhammer, Hurtado and Krasser (2002) that the answer is yes.

## Sources

- [The Open Problems Project, problem 38](https://topp.openproblem.net/p38), Statement and Status/Conjectures.
- S.-W. Cheng, T. K. Dey and J. R. Shewchuk, [*Delaunay Mesh Generation*, Chapter 2](https://people.eecs.berkeley.edu/~jrs/papers/meshbook/chapter2.pdf), CRC Press, 2012, Definition 2.1, pp. 31–32: vertex set and support of a point-set triangulation.
