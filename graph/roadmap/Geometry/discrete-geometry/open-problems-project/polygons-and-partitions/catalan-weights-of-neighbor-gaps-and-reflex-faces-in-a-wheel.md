# Catalan weights of neighbor gaps and reflex faces in a wheel

Let $S$ consist of the $h\ge 3$ vertices of a convex polygon and one point $p$ strictly inside it,
with no three points of $S$ collinear. Call this configuration a wheel. Write $T(S)$ for the
number of triangulations and $P(S)$ for the number of
[pointed pseudotriangulations](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/pseudotriangulations-of-a-planar-point-set.md).
Count distinct straight-line edge sets on the given labeled points, not isomorphism classes.
Write $C_m$ for the $m$th [Catalan number](../../../../Combinatorics/catalan-numbers-lattice-paths/catalan-numbers/catalan-numbers-by-convolution/the-catalan-numbers-by-convolution.md).

Let $\mathcal N$ consist of the subsets of hull vertices whose convex hull contains $p$ in its
interior. For $B\in\mathcal N$ let $d_1,\ldots,d_{|B|}$ be the gaps between consecutive members
of $B$ around the hull, measured in hull edges and including the last gap back to the first vertex.
The number of triangulations in which $B$ is the set of neighbors of $p$ is the product below,
and the total is

$$
T(S)=\sum_{B\in\mathcal N}\prod_{i=1}^{|B|} C_{d_i-1} .
$$

A unit gap contributes $C_0=1$. Each subset is counted once, without a distinguished start.

In a pointed pseudotriangulation the unique bounded face with a reflex angle at $p$ has three
hull corners. For a three-element $B\in\mathcal N$, write its vertices in cyclic order as
$X,Y,Z$, with gaps $a,b,c$ from $X$ to $Y$, $Y$ to $Z$, and $Z$ to $X$, respectively. The
number with reflex face $XYZp$ is $C_{a-1}C_{b-1}C_c$. The segment $ZX$ is not a side of that
face, but it may still be an edge of the subdivision. Thus

$$
P(S)=\sum_{\substack{B\in\mathcal N\\ |B|=3}}
\left(C_{a-1}C_{b-1}C_c+C_{b-1}C_{c-1}C_a+C_{c-1}C_{a-1}C_b\right).
$$

The three terms count the three choices of the corner not adjacent to $p$ on the face,
even when some gaps are equal.

## Depends on

- [Pseudotriangulations of a planar point set](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/pseudotriangulations-of-a-planar-point-set.md)
- [Straight-line triangulation](../../../../ComputerScience/computational-geometry/delaunay-triangulations/delaunay-triangulation.md), without the Delaunay condition
- [Convex hull of a finite planar point set](../../../../ComputerScience/computational-geometry/convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)
- [The Catalan numbers by convolution](../../../../Combinatorics/catalan-numbers-lattice-paths/catalan-numbers/catalan-numbers-by-convolution/the-catalan-numbers-by-convolution.md)

## Proof depends on

- [Plane graph of a pseudotriangulation](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/plane-graph-of-a-pseudotriangulation.md)
- [A diagonal splits a simple polygon into two simple polygons](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/a-diagonal-splits-a-simple-polygon-into-two-simple-polygons.md)

## Expansion

Separate the triangulation count for a convex cap from the sum over all choices of extra
neighbors on the hull arc opposite the reflex face.

## Sources

- D. Randall, G. Rote, F. Santos and J. Snoeyink, *Counting triangulations and pseudo-triangulations of wheels*, Proceedings of the 13th Canadian Conference on Computational Geometry (2001), 149–152, Corollary 5 (not read; unverified), for the one-interior-point comparison.
- The two weighted counts are derived here.
