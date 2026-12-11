# Charge of a blue pentagon with one red diagonal

Let $A$ and $B$ be finite disjoint sets of red and blue great circles on a unit sphere, with $|A|\ge3$ and $|B|\ge2$. Suppose the ordinary vertices of $A\cup B$ (points on exactly two circles) are precisely the pairwise red intersections, and that the circle weights are positive and sum to $1$ at each vertex of $A\cup B$. Assume that the blue arrangement has no digons and each blue triangle shares an edge with at most one bad $2$-quadrangle, a blue quadrangle with two red diagonals and no vertex on a red circle and at least three blue circles. Let $f$ be a blue face with five boundary edges and precisely one red diagonal (an arc of a red circle crossing $f$ between two of its vertices). Call a boundary edge of $f$ **eligible** when neither endpoint lies on that red diagonal. Its charges after Steps 1, 2 and 3 satisfy $\operatorname{ch}_1(f)\ge1$, $\operatorname{ch}_2(f)\ge3/4$ and $\operatorname{ch}_3(f)\ge1/2$, respectively.

## Depends on

- [Spherical great-circle arrangements](great-circle-arrangements.md)
- [Charges in the blue arrangement through Step 3](blue-arrangement-charge-transfers.md)

## Proof depends on

- [Intersections on blue circles are vertices of the blue arrangement](blue-circles-cross-only-at-blue-vertices.md)
- [Quadrangle criterion for the dual of the failed Fano configuration](failed-fano-quadrangle-criterion.md)
- [Sphere-dual of a failed Fano configuration](sphere-dual-failed-fano-configuration.md)

## Expansion

Claim 7 uses at most one bad $2$-quadrangle for the Step 2 loss and at most one paid bad triangle for the Step 3 loss. The journal does not detail why the two endpoints of the eligible edge cannot both give rise to a Step 3 payment.

Derived here, not stated by the cited sources: The diagonal joins nonconsecutive vertices of the pentagon, leaving only one eligible edge. To justify the Step 3 bound in the local picture of Fig. 5(c), rule out two paying corners of that edge. Two such triangles would border opposite edges of the same bad $2$-quadrangle. Claim 4 would then make $A\cup B$ the sphere-dual of a failed Fano configuration. Its blue arrangement has four circles (Theorem 3 and Fig. 3, p. 6); each face has at most one edge on each circle, so it has no pentagon.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, Theorem 3 and Fig. 3 (p. 6) and §2 (no digons, p. 7; Claim 4 and Fig. 4, p. 8; Steps 1–3 and Fig. 5, pp. 9–11; the one-diagonal case in the proof of Claim 7, p. 12).
