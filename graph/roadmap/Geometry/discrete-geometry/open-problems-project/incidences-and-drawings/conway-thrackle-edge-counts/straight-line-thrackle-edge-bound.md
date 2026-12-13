# A straight-line thrackle has at most as many edges as vertices

Let a finite simple graph be drawn in the plane with distinct vertices and straight segments for its edges, each avoiding all vertices other than its endpoints. Suppose incident edges meet only at their common endpoint and nonincident edges meet once at a proper crossing. Then the drawing has at most as many edges as vertices.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md), restricted here to straight segments.

## Proof depends on

The straight-line case is classical. The argument needs the straight-segment hypothesis; the result does not give the same inequality for drawings by general arcs.

## Expansion

Separate the geometric step for the segments from the edge count. Preserve the distinction between an intersection at a shared endpoint and a crossing in the interiors of two nonincident segments. Do not replace the hypothesis by odd crossing parity or assume the vertices lie in convex position.

## Sources

- L. Lovász, J. Pach, and M. Szegedy, [*On Conway’s Thrackle Conjecture*](https://doi.org/10.1007/PL00009322), *Discrete & Computational Geometry* 18 (1997), 369–376, §1, specifically the paragraph after the conjecture; it records the straight-line result and cites Fenchel–Sutherland and Pach–Agarwal.
- R. Fulek and J. Pach, [*A computational approach to Conway’s thrackle conjecture*](https://doi.org/10.1016/j.comgeo.2011.02.001), *Computational Geometry* 44 (2011), 345–355, §1, which discusses the earlier segment formulation and the graph formulation attributed to Erdős and Perles.
