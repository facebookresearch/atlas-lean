# Pointed pseudotriangulations of a point set with at most one interior point

Let $S$ be a set of $n \ge 3$ points in the plane, no three on a line. Let $T(S)$ be the number of its triangulations and $P(S)$ the number of its [pointed pseudotriangulations](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/pseudotriangulations-of-a-planar-point-set.md), and let $C_m$ be the $m$th [Catalan number](../../../../Combinatorics/catalan-numbers-lattice-paths/catalan-numbers/catalan-numbers-by-convolution/the-catalan-numbers-by-convolution.md).

1. If all points of $S$ are vertices of its convex hull, then every pseudotriangulation of $S$ is a triangulation, every triangulation is pointed, and $P(S) = T(S) = C_{n-2}$.
2. If exactly one point of $S$ is not a vertex of its convex hull, then

    $$
    P(S) - T(S) = C_{n-2}.
    $$

    The difference does not depend on where the interior point lies. In particular $P(S) > T(S)$.

So for these sets the answer to the [question on the number of pointed pseudotriangulations](counting-pointed-pseudotriangulations.md) is yes: there are at least as many of them as triangulations, with equality only in convex position.

## Depends on

- [Pseudotriangulations of a planar point set](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/pseudotriangulations-of-a-planar-point-set.md)
- [Delaunay triangulation](../../../../ComputerScience/computational-geometry/delaunay-triangulations/delaunay-triangulation.md)
- [Convex hull of a finite planar point set](../../../../ComputerScience/computational-geometry/convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)
- [The Catalan numbers by convolution](../../../../Combinatorics/catalan-numbers-lattice-paths/catalan-numbers/catalan-numbers-by-convolution/the-catalan-numbers-by-convolution.md)

## Proof depends on

- [The Catalan numbers by convolution](../../../../Combinatorics/catalan-numbers-lattice-paths/catalan-numbers/catalan-numbers-by-convolution/the-catalan-numbers-by-convolution.md)

## Expansion

A good expansion moves the interior point across one diagonal of the convex hull at a time and shows that both numbers change by the same amount. It ends with an interior point close to an edge of the hull.

## Sources

- D. Randall, G. Rote, F. Santos and J. Snoeyink, *Counting triangulations and pseudo-triangulations of wheels*, Proceedings of the 13th Canadian Conference on Computational Geometry (2001), 149–152, Corollary 5, whose Catalan number is $C_{n-2}$ in the numbering used here (not read; unverified), for the case of one interior point. The proof is derived here.
