# Exactly the evil triangles have negative charge before Step 4

Let $A$ and $B$ be finite disjoint sets of red and blue great circles on a unit sphere, with $|A|\ge 3$ and $|B|\ge 2$. Suppose that the ordinary vertices of $A\cup B$ (points on exactly two circles of $A\cup B$) are exactly the intersections of pairs of distinct red circles. The circles have positive weights summing to $1$ at each vertex of $A\cup B$, with red weights $1/2$. Assume that the blue arrangement has no digons, each bad triangle shares an edge with exactly one bad $2$-quadrangle, and $A\cup B$ is not the sphere-dual of a failed Fano configuration. A bad $2$-quadrangle has two red diagonals (arcs of red circles crossing the face interior between its vertices) and no vertex on a red circle and at least three blue circles; a bad triangle is a blue triangle sharing an edge with such a quadrangle.

Starting with charge $k-3$ on a $k$-sided blue face and on a vertex on $k$ blue circles, apply Steps 1–3 of the blue discharging rule. In Step 3, for each bad triangle $t$ with unique bad $2$-quadrangle neighbour $d$, take $1/4$ from each blue face $f$ with at least five edges that shares a vertex with $t$ and an edge with $d$, and give it to $t$. A blue face or vertex then has negative charge if and only if it is an evil triangle, meaning a bad triangle that received no charge in Step 3. Its charge in that case is $-1/4$.

## Depends on

- [Spherical great-circle arrangements](great-circle-arrangements.md)
- [Charges in the blue arrangement through Step 3](blue-arrangement-charge-transfers.md)
- [Sphere-dual of a failed Fano configuration](sphere-dual-failed-fano-configuration.md)

## Proof depends on

- [Nonnegative crossing charges after Step 1](nonnegative-charge-at-blue-crossings.md), since Steps 2 and 3 move charge only between faces.
- [Step 1 charge bound for blue faces with red diagonals](blue-face-charge-bound-after-step-one.md), since triangles have no red diagonals and leave Step 1 with zero charge.
- [Nonnegative quadrangle charges after Step 2](nonnegative-charge-on-blue-quadrangles.md), since Step 3 only moves charge from larger faces to triangles.
- [Nonnegative charge on large blue faces after Step 3](nonnegative-charge-on-large-blue-faces.md) (Claim 7), for all faces with at least five edges.

## Informally uses

- [A blue triangle borders at most one bad two-diagonal quadrangle](blue-triangles-at-most-one-bad-quadrangle.md), which supplies the one-neighbour hypothesis in the classification proof (Claim 3 in the authors' version).

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, Theorem 3 and §2, Table 1 (p. 7), Steps 1–3 and Figs. 5–7 (pp. 9–12, including pp. 11–12 for Claim 7), and the conclusion preceding and at the start of Step 4 (p. 12).
