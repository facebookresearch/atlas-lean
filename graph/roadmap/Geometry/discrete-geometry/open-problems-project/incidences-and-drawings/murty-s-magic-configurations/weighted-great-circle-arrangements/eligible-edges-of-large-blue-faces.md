# Eligible edges of a blue face with at least six sides

Let $A$ and $B$ be finite disjoint sets of red and blue great circles on a unit sphere, with $|A|\ge3$ and $|B|\ge2$. Suppose the ordinary intersections of $A\cup B$ (those on exactly two circles) are precisely the intersections of pairs of distinct red circles, and all circle weights are positive and sum to $1$ at each intersection of $A\cup B$. Assume the blue arrangement has no digons. Let $f$ be a face of the blue arrangement with $k\ge6$ boundary edges and $r$ red diagonals, the arcs of red circles crossing $f$ between two of its vertices. Call a boundary edge of $f$ **eligible** when neither endpoint lies on a red diagonal of $f$. There are exactly $k-2r$ vertices of $f$ that are not endpoints of any of its red diagonals, and at most $k-2r$ eligible boundary edges.

## Depends on

- [Spherical great-circle arrangements](great-circle-arrangements.md)
- [Charges in the blue arrangement through Step 3](blue-arrangement-charge-transfers.md), for red diagonals.

## Proof depends on

- [Intersections on blue circles are vertices of the blue arrangement](blue-circles-cross-only-at-blue-vertices.md)

## Expansion

Derived here, not stated by the cited sources: In the boundary cycle, allocate each edge with both endpoints free of red diagonals to its first vertex in cyclic order. No two edges are allocated to the same vertex. Distinct red diagonals use distinct endpoints since a red–red crossing cannot be on a blue circle. Claim 7 uses the count to bound Step 2, where a common edge with a bad $2$-quadrangle has neither endpoint on a red diagonal of $f$.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, Theorem 3 (p. 6) and §2 (no digons, p. 7; red diagonals and their endpoints, Step 1, pp. 9–10; common-edge restriction in Step 2 and the boundary count in the first paragraph of the proof of Claim 7, p. 11).
