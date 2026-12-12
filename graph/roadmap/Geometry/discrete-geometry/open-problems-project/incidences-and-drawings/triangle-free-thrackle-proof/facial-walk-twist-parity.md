# Facial walks traverse an even number of twisted edges

Let a finite simple connected graph be [embedded in the real projective
plane](../graph-embeddings-in-the-two-planes.md), with no crossings. Choose a
[rotation scheme](../facial-corners-in-a-rotation-scheme.md) for this embedding:
local orientations of small vertex disks, the corresponding cyclic orders
of edge ends, and a twist bit for each edge. An edge is *twisted* if carrying
the orientation from one endpoint along the edge disagrees with the chosen
orientation at the other endpoint. The twist bit is the same when the edge
is traversed in the opposite direction.

For a [face](../face-size-in-a-graph-embedding.md), trace its boundary by
following the sides of edges, turning through consecutive edge ends at
vertices, and returning to the starting directed side. The resulting facial
walk traverses an even number of twisted edges, counting each traversal
separately, including repeated uses of the same edge.

## Depends on

- [Graph embeddings in the plane and projective plane](../graph-embeddings-in-the-two-planes.md)
- [Face size in a graph embedding](../face-size-in-a-graph-embedding.md)
- [Facial corners in a rotation scheme](../facial-corners-in-a-rotation-scheme.md)

## Proof depends on

None.

## Sources

- M. N. Ellingham, “Construction Techniques for Graph Embeddings,” *2014 PhD Summer School in Discrete Mathematics*, University of Primorska Press, Famnit Lectures 3 (2014), [viewer p. 18](https://www.hippocampus.si/ISBN/978-961-6832-93-9/files/basic-html/page18.html), “Rotation schemes” and “Face tracing for rotation projections.” The trace switches sides exactly at twisted edges and closes at its starting side.
- G. Cairns and Y. Nikolayevsky, [*Generalized Thrackle Drawings of Non-bipartite Graphs*](https://doi.org/10.1007/s00454-008-9095-5), *Discrete & Computational Geometry* 41 (2009), §1 (local orientation along a curve), and §5, p. 127 (two-sided facial boundaries in cellular embeddings).
