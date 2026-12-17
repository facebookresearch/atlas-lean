# Counting pointed pseudotriangulations

**Question as posed (TOPP 40).** Partition the convex hull of a planar point set into pseudotriangles (simple polygons with three convex corners) using the given points as vertices. Is the number of pointed pseudotriangulations, those using the fewest edges among all pseudotriangulations of that same point set, always at least the number of ordinary triangulations? Can equality occur outside convex position?

## Depends on

- [Convex hull of a finite planar point set](../../../../ComputerScience/computational-geometry-and-graphics/planar-and-combinatorial-geometry/convex-hull-algorithms/part-01/convex-hull-of-a-finite-planar-point-set.md)
- [Straight-line triangulation of a planar point set (the underlying definition, without the Delaunay condition)](../../../../ComputerScience/computational-geometry-and-graphics/proximity-and-geometric-algorithms/delaunay-triangulations/part-01/delaunay-triangulation.md)

## Proof depends on

The question does not assume an answer.

## Expansion

Fix the input point set before minimizing the edge count. Count all pseudotriangulations attaining that minimum and compare this count with the number of triangulations of the same sites.

## Sources

- [The Open Problems Project, problem 40](https://topp.openproblem.net/p40).
