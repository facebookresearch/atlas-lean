# Counting pointed pseudotriangulations

**Question as posed (TOPP 40).** Partition the convex hull of a planar point set into pseudotriangles (simple polygons with three convex corners) using the given points as vertices. Is the number of pointed pseudotriangulations, those using the fewest edges among all pseudotriangulations of that same point set, always at least the number of ordinary triangulations? Can equality occur outside convex position?

For a finite set $S\subset\mathbb R^2$ of at least three points, no three on a line, let $T(S)$ be the number of its triangulations and $P(S)$ the number of its [pointed pseudotriangulations](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/pseudotriangulations-of-a-planar-point-set.md). These are the pseudotriangulations with the [fewest edges](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/number-of-edges-of-a-pseudotriangulation.md), namely $2|S|-3$. The question is whether

$$
P(S)\ge T(S)
$$

for all $S$, and whether $P(S)=T(S)$ only if all points of $S$ are vertices of its convex hull. Both numbers are taken for the same set $S$. The question is read for sets in general position, with no three points on a line.

Both answers are yes for the sets with [at most one interior point](pointed-pseudotriangulations-with-at-most-one-interior-point.md).

## Depends on

- [Pseudotriangulations of a planar point set](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/pseudotriangulations-of-a-planar-point-set.md)
- [Number of edges of a pseudotriangulation](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/number-of-edges-of-a-pseudotriangulation.md)
- [Convex hull of a finite planar point set](../../../../ComputerScience/computational-geometry/convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)
- [Straight-line triangulation of a planar point set (the underlying definition, without the Delaunay condition)](../../../../ComputerScience/computational-geometry/delaunay-triangulations/delaunay-triangulation.md)

## Proof depends on

The question does not assume an answer.

## Sources

- [The Open Problems Project, problem 40](https://topp.openproblem.net/p40).
