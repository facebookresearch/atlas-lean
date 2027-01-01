# Delaunay stretch of at least 1.5810 in convex position

There is a finite set $P$ in the plane for which all sites are vertices of the convex hull of $P$ and some Delaunay triangulation $T$ of $P$ has stretch factor at least $1.5810$. The construction chooses $T$ among the triangulations allowed at cocircular sites.

## Remarks

The source's claims beyond the statement above.

Bose et al. (§2, p. 123, immediately after Theorem 2) report two sizes for their construction: $18$ points suffice for stretch strictly above $\pi/2$, and $222$ suffice for stretch strictly above $1.5810$.

## Depends on

- [Sets containing a convex $n$-gon](../../../part-01/convex-and-general-position-of-point-sets/has-convex-ngon.md), taking the whole set as the vertices.
- [Stretch factor of a Delaunay triangulation](stretch-factor.md), including the convention for cocircular sites.

## Proof depends on

- [Comparing a circular arc with a detour along a chord](arc-and-chord-comparison.md) (Observation 1).
- The two sampled semicircles, choice of diagonals and shortest-path comparison in §2, Figure 3 and the discussion before Theorem 2.

## Expansion

Separate the triangulation of the sampled semicircles in Figure 3 from the comparison of the two types of paths between the marked points. Record the finite sample estimate separately from the limiting ratio.

## Sources

- P. Bose, L. Devroye, M. Löffler, J. Snoeyink and V. Verma, *Almost all Delaunay triangulations have stretch factor greater than $\pi/2$*, Computational Geometry 44 (2011), 121–127, §1, p. 121 (choice of triangulation), and §2, pp. 122–123 (Observation 1, Figure 3, Theorem 2 and the sentence following it).
