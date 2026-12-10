# Vertices and edges of a polygon

An $n$-vertex polygon in a set $P$ is an indexed sequence of $n$ points of $P$, read in cyclic order. Here $n$ can be any nonnegative integer, including zero, and vertices need not be distinct.

## Idea

The vertex sequence tells us which points to join and in what order. When the points lie in an affine space, each successive pair determines an edge parametrisation. Taking the union of the edge segments gives the boundary without choosing an interior.

## Statements

- [Polygon as an indexed vertex sequence](indexed-polygon.md)
- [Affine parametrisation of a polygon edge](edge-parametrisation.md)
- [Edge segment of a polygon](edge-segment.md)
- [Boundary of a polygon](boundary.md)
- [Nondegenerate edges of a polygon](nondegenerate-edges.md)
- [Minimum vertex count for a nonempty polygon with nondegenerate edges](two-vertex-bound.md)
- [Nondegenerate vertices of a polygon](nondegenerate-vertices.md)
- [Nondegenerate vertices imply nondegenerate edges](nondegenerate-vertices-imply-nondegenerate-edges.md)

## In Mathlib

- [The edge segment is the image of the unit interval under the edge parametrisation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Polygon/Basic.lean#L66 "Polygon.edgeSet_eq_image_edgePath").
- [Over a nontrivial ring, a nonempty polygon with nondegenerate vertices has at least three vertices](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Polygon/Basic.lean#L88 "Polygon.HasNondegenerateVertices.three_le").
