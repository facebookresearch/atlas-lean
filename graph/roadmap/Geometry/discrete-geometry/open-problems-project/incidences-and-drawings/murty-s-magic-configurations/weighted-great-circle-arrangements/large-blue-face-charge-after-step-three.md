# Nonnegative charge on large blue faces after Step 3

Let $A$ and $B$ be finite disjoint sets of red and blue great circles, respectively, on a unit sphere, with $|A|\ge3$ and $|B|\ge2$. Suppose that the ordinary vertices of $A\cup B$ (points on exactly two circles) are precisely the pairwise red intersections, and that the circle weights are positive and sum to $1$ at each vertex of $A\cup B$. Assume that the blue arrangement has no digons and that any blue triangle shares an edge with at most one bad $2$-quadrangle. A bad $2$-quadrangle is a blue quadrangle with two red diagonals and no vertex on a red circle and at least three blue circles. Then each face of the blue arrangement with at least five boundary edges has nonnegative charge $\operatorname{ch}_3$ after Step 3.

## Depends on

- [Spherical great-circle arrangements](great-circle-arrangements.md)
- [Charges in the blue arrangement through Step 3](blue-arrangement-charge-transfers.md)

## Proof depends on

- [Intersections on blue circles are vertices of the blue arrangement](blue-circles-cross-only-at-blue-vertices.md)
- [Eligible edges of a blue face with at least six sides](eligible-edges-of-large-blue-faces.md)
- [Charge of a blue pentagon with no red diagonals](zero-diagonal-blue-pentagon-charge.md)
- [Charge of a blue pentagon with one red diagonal](one-diagonal-blue-pentagon-charge.md)
- [Charge of a blue pentagon with two red diagonals](two-diagonal-blue-pentagon-charge.md)

## Expansion

For a face with $k\ge6$ edges and $r$ red diagonals, Claim 7 starts at $\operatorname{ch}_1\ge k-3-r$. It bounds the Step 2 losses by $(k-2r)/4$ using the eligible-edge count, and the Step 3 losses by another $(k-2r)/4$ using the count of bad triangles to which the face pays charge. The resulting bound is $\operatorname{ch}_3\ge k/2-3\ge0$. For $k=5$ there can be zero, one or two diagonals: red circles meet the blue boundary only at vertices, and distinct red diagonals cannot share an endpoint there. The separate pentagon bounds cover all three cases.

Derived here, not stated by the cited sources: For the Step 3 count with $k\ge6$, justify assigning each paid triangle to an endpoint of the donor's common edge with the bad $2$-quadrangle, as in Fig. 5(c). Each such endpoint is free of red diagonals of the donor and, because just two blue circles pass through it, there is at most one triangle to pay there. The journal gives the bound $k-2r$ without detailing this assignment.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, Theorem 3 (p. 6), §2 (no digons, p. 7; Steps 1–3 and Fig. 5, pp. 9–11; restriction on bad triangle neighbours before Step 3, p. 11; Claim 7 and its proof, pp. 11–12).
