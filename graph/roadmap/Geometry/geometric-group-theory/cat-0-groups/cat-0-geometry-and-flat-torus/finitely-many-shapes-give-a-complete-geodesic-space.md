# A piecewise Euclidean complex with finitely many shapes is a complete geodesic space

A *piecewise Euclidean complex* $X$ is a cell complex whose closed cells are convex polytopes in Euclidean spaces, such that every face of a cell is a cell, with the induced metric, and the intersection of two closed cells is empty or a common face of both. If $X$ is connected, the distance $d(x,y)$ of two points is the infimum of the lengths of the piecewise linear paths from $x$ to $y$, that is, of the paths made of finitely many segments, each contained in a closed cell.

**Theorem.** Let $X$ be a connected piecewise Euclidean complex whose cells have only finitely many isometry types. Then $d$ is a metric, and $(X,d)$ is a complete [geodesic space](../../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-space.md).

The complex need not be locally finite.

## Depends on

- [Geodesic metric space](../../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-space.md)
- [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md)

## Proof depends on

None yet; see the Expansion.

## Expansion

A good expansion proves that every point has a positive distance from the union of the closed cells that do not contain it, and bounds the number of segments that a path of bounded length needs. Then a shortest path is found among finitely many shapes of chains of cells.

## Sources

- Michael W. Davis, *The Geometry and Topology of Coxeter Groups*, London Mathematical Society Monographs 32, Princeton University Press, 2008, [DOI 10.1515/9781400845941](https://doi.org/10.1515/9781400845941), Proposition I.3.4 (not read; unverified).
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [doi:10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Theorem I.7.19 (not read; unverified).
