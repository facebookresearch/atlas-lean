# Pointed spanning trees inside a triangulation

**Question as posed (TOPP 50).** Does every triangulation of a finite planar point set in general position contain, as a subgraph, a spanning tree in which every vertex is pointed? A vertex of a plane graph is pointed if some face incident to it has an angle greater than $\pi$ at that vertex.

The points keep their given positions, and the edges are straight segments. Let $T$ be a spanning tree whose edges are edges of the triangulation. The *angles* of $T$ at a point $v$ are the angles between edges of $T$ that are consecutive in the circular order around $v$. They add up to $2\pi$. If $v$ has only one edge in $T$, its only angle is $2\pi$. The point $v$ is *pointed* in $T$ when one of these angles is greater than $\pi$. Equivalently, all edges of $T$ at $v$ lie, apart from $v$ itself, strictly on one side of some line through $v$. The edges of the triangulation that are not in $T$ do not count.

**Published result.** Aichholzer, Huemer and Krasser constructed triangulations that contain no such tree.

## Depends on

- [Spanning tree within an edge set](../../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/is-spanning-tree-in.md)
- [Sets with no three collinear points](../../part-01/convex-and-general-position-of-point-sets/non-trilinear.md)
- [Straight-line triangulation of a planar point set (the underlying definition, without the Delaunay condition)](../../../../ComputerScience/computational-geometry/delaunay-triangulations/delaunay-triangulation.md)

## Proof depends on

The question does not assume an answer.

## Sources

- [The Open Problems Project, problem 50](https://topp.openproblem.net/p50).
- [Triangulations without pointed spanning trees](https://doi.org/10.1016/j.comgeo.2007.07.006).
