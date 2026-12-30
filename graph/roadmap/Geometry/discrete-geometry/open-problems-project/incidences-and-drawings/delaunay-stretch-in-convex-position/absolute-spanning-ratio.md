# An absolute spanning ratio in convex position

An absolute spanning ratio means that one finite constant $t\ge 1$ works for all the following choices. Take any finite planar set $P$ of at least three points, each a vertex of the convex hull of $P$. Choose any Delaunay triangulation $T$ of $P$ under the convention of Bose et al. (§1). The assertion is that the stretch factor of $T$ is at most $t$.

## Depends on

- [Sets containing a convex $n$-gon](../../../part-01/convex-and-general-position-of-point-sets/has-convex-ngon.md), using all the sites.
- [Stretch factor of a Delaunay triangulation](stretch-factor.md), with the convention of Bose et al.

## Proof depends on

- Bose et al. (§1, p. 121) credit Cui, Kanj and Xia with an upper bound of $2.33$ in convex position.

## Expansion

Source check: verify the hypotheses of the upper-bound proof cited by Bose et al., in particular its treatment of cocircular sites, and link its proof steps. The separate [spanner theorem](../../../../../ComputerScience/computational-geometry/delaunay-triangulations/the-delaunay-triangulation-is-a-geometric-spanner.md) assumes that no four sites lie on a circle.

## Sources

- P. Bose, L. Devroye, M. Löffler, J. Snoeyink and V. Verma, *Almost all Delaunay triangulations have stretch factor greater than $\pi/2$*, Computational Geometry 44 (2011), 121–127, §1, p. 121 (spanner bounds and the report of the convex-position upper bound, reference 5).
