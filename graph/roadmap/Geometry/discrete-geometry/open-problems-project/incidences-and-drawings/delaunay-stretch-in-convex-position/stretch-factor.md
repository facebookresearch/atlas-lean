# Stretch factor of a Delaunay triangulation

Let $P$ be a finite set of points in the plane, not all on one line, and let $T$ be a Delaunay triangulation of $P$. The open circumdisk of each triangle must contain no site of $P$, but additional sites may lie on its boundary. Any triangulation of the polygon formed by the sites on such a circle is allowed.

Give every edge of $T$ its Euclidean length. For distinct $p,q\in P$, let $d_T(p,q)$ be the minimum total length of an edge path from $p$ to $q$ in $T$. The **stretch factor** (dilation or spanning ratio) of this choice of $T$ is

$$
\max_{p,q\in P,\ p\ne q} \frac{d_T(p,q)}{\|p-q\|}.
$$

Here $\|p-q\|$ is the straight-line distance. For a real number $t\ge 1$, the geometric $t$-spanner condition asks that every such ratio be at most $t$.

## Depends on

- [Delaunay triangulation](../../../../../ComputerScience/computational-geometry/delaunay-triangulations/delaunay-triangulation.md)
- [Cocircular points](../../../../../ComputerScience/computational-geometry/delaunay-triangulations/cocircular.md)
- [Weighted distance](../../../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/weighted-distance/weighted-dist.md)
- [Geometric spanner](../../../../../ComputerScience/computational-geometry/well-separated-pair-decompositions/geometric-spanner.md)

## Proof depends on

None. This is a definition.

## Sources

- P. Bose, L. Devroye, M. Löffler, J. Snoeyink and V. Verma, *Almost all Delaunay triangulations have stretch factor greater than $\pi/2$*, Computational Geometry 44 (2011), 121–127, §1, p. 121 (Euclidean edge weights, stretch, spanners and the empty-circle convention).
