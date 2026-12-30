# The proposed half-pi dilation bound in convex position

**Question as posed (TOPP 71).** Take a finite planar set in convex position, with each point a vertex of its convex hull. Does its Delaunay triangulation give, for every pair of vertices, an edge path of total Euclidean length at most $\pi/2$ times their direct distance?

**Published result.** No. Bose, Devroye, Löffler, Snoeyink and Verma construct a finite set in convex position whose Delaunay triangulation has dilation greater than $1.5810$, hence greater than $\pi/2$.

Related Atlas material: [The Delaunay triangulation is a geometric spanner](../../../../ComputerScience/computational-geometry/delaunay-triangulations/the-delaunay-triangulation-is-a-geometric-spanner.md).

## Depends on

- [Geometric spanner](../../../../ComputerScience/computational-geometry/well-separated-pair-decompositions/geometric-spanner.md)
- [Delaunay triangulation](../../../../ComputerScience/computational-geometry/delaunay-triangulations/delaunay-triangulation.md)
- [Sets containing a convex $n$-gon](../../part-01/convex-and-general-position-of-point-sets/has-convex-ngon.md), with all sites as vertices.
- [Stretch factor of a Delaunay triangulation](delaunay-stretch-in-convex-position/stretch-factor.md). Bose et al. allow any triangulation of sites on a circle whose open disk contains no site.

## Proof depends on

The question does not assume an answer.

- For the published answer: [Delaunay stretch of at least 1.5810 in convex position](delaunay-stretch-in-convex-position/convex-position-lower-bound.md). The strict inequality above is the one reported for $222$ points immediately after Theorem 2.

## Expansion

Source check: verify how TOPP 71 formulates the question when the Delaunay triangulation is not unique. The convention given here is that of Bose et al.

## Sources

- [The Open Problems Project, problem 71](https://topp.openproblem.net/p71).
- Bose et al., [Almost all Delaunay triangulations have stretch factor greater than $\pi/2$](https://doi.org/10.1016/j.comgeo.2010.09.009), *Computational Geometry* 44 (2011), 121–127.
- Bose et al., §1, pp. 121–122 (cocircular sites and the separate existence of [an absolute spanning ratio](delaunay-stretch-in-convex-position/absolute-spanning-ratio.md) without fixing it at $\pi/2$); §2, p. 123, Figure 3, Theorem 2 and the sentence following it (the chosen triangulation and the numerical bounds).
