# The blue great-circle arrangement has no digons

Let $A$ and $B$ be finite disjoint sets of red and blue great circles on a unit sphere, with $|A|\ge 3$ and $|B|\ge 2$. Suppose the ordinary vertices of $A\cup B$ (points on exactly two of its circles) are precisely the intersections of pairs of distinct red circles. Suppose also that the circles have positive weights summing to $1$ at each vertex of $A\cup B$. Then no face of the arrangement of $B$ has two edges.

## Depends on

- [Spherical great-circle arrangements](great-circle-arrangements.md)

## Proof depends on

- [Intersections on blue circles are vertices of the blue arrangement](blue-circles-cross-only-at-blue-vertices.md), using its ordinary-vertex condition.

## Proof sketch

The two edges of a digon meet at two antipodal points $p$ and $-p$. Each edge is a semicircle of its blue boundary circle. If another blue circle missed $p$, its two antipodal intersections with a boundary circle would split between the two open semicircles, so it would subdivide a boundary edge. Hence all the blue circles pass through both $p$ and $-p$. At least one red circle misses $p$: if two red circles passed through $p$, their intersection with a blue circle present there would not be ordinary. A red circle missing $p$ meets a blue circle away from both $p$ and $-p$, where no other blue circle passes. This contradicts the blue intersection property.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, §2 (p. 7), the observation excluding size-two faces immediately before Claim 4. The argument uses only the ordinary-vertex condition.
