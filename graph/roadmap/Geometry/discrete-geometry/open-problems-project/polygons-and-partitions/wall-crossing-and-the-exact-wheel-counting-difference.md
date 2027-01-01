# Wall crossing and the exact wheel counting difference

Let $S$ be a set of $n\ge 3$ labeled points in the plane, no three collinear, with at most one
point in the interior of the convex hull. Let $T(S)$ count its triangulations and $P(S)$ its
[pointed pseudotriangulations](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/pseudotriangulations-of-a-planar-point-set.md),
in both cases by distinct straight-line edge sets on $S$. Write $C_m$ for the $m$th
[Catalan number](../../../../Combinatorics/catalan-numbers-lattice-paths/catalan-numbers/catalan-numbers-by-convolution/the-catalan-numbers-by-convolution.md).

In convex position every pseudotriangulation is a triangulation, every triangulation is pointed,
and $P(S)=T(S)=C_{n-2}$.

With exactly one interior point $p$, keep the $h=n-1$ hull vertices fixed. Suppose $p$ crosses
a single hull diagonal transversely away from its intersections with other diagonals. Let $a$
be the number of hull edges on the arc on the side being left and $b$ the number on the side
being entered, so $a+b=h$. For the sets $S_-$ and $S_+$ just before and just after the crossing,

$$
P(S_+)-P(S_-)=T(S_+)-T(S_-)=C_{a-1}C_b-C_{b-1}C_a .
$$

For every position of $p$ satisfying the hypotheses,

$$
P(S)-T(S)=C_{n-2}>0 .
$$

Thus for the [counting question](counting-pointed-pseudotriangulations.md) restricted to sets
with at most one interior point, $P(S)\ge T(S)$ with equality exactly in convex position.

## Depends on

- [Pseudotriangulations of a planar point set](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/pseudotriangulations-of-a-planar-point-set.md)
- [Straight-line triangulation](../../../../ComputerScience/computational-geometry/delaunay-triangulations/delaunay-triangulation.md), without the Delaunay condition
- [Convex hull of a finite planar point set](../../../../ComputerScience/computational-geometry/convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)
- [The Catalan numbers by convolution](../../../../Combinatorics/catalan-numbers-lattice-paths/catalan-numbers/catalan-numbers-by-convolution/the-catalan-numbers-by-convolution.md)

## Proof depends on

- [Catalan weights of neighbor gaps and reflex faces in a wheel](catalan-weights-of-neighbor-gaps-and-reflex-faces-in-a-wheel.md)
- [A diagonal splits a simple polygon into two simple polygons](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/a-diagonal-splits-a-simple-polygon-into-two-simple-polygons.md)

## Expansion

Separate the change at one diagonal from the evaluation near a hull edge. When several
diagonals meet, vary the path of the interior point while keeping its endpoints fixed.

## Sources

- D. Randall, G. Rote, F. Santos and J. Snoeyink, *Counting triangulations and pseudo-triangulations of wheels*, Proceedings of the 13th Canadian Conference on Computational Geometry (2001), 149–152, Corollary 5 (not read; unverified), for the one-interior-point case, with Catalan number $C_{n-2}$ in this numbering.
- The wall-crossing formula and the proof of the restricted comparison are derived here.
