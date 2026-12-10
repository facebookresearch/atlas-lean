# Charge of a blue pentagon with no red diagonals

Let $A$ and $B$ be finite disjoint sets of red and blue great circles on a unit sphere, with $|A|\ge3$ and $|B|\ge2$. Suppose the ordinary vertices of $A\cup B$ (points on exactly two circles) are precisely the pairwise red intersections, and that the circle weights are positive and sum to $1$ at each vertex of $A\cup B$. Assume that the blue arrangement has no digons and each blue triangle shares an edge with at most one bad $2$-quadrangle, a blue quadrangle with two red diagonals and no vertex on a red circle and at least three blue circles. For a blue face $f$ with five boundary edges and no red diagonal (no red arc crossing $f$ between two of its vertices), the charge $\operatorname{ch}_3(f)$ after Step 3 is at least $0$.

## Depends on

- [Spherical great-circle arrangements](great-circle-arrangements.md)
- [Charges in the blue arrangement through Step 3](blue-arrangement-charge-transfers.md)

## Proof depends on

- [Intersections on blue circles are vertices of the blue arrangement](blue-circles-cross-only-at-blue-vertices.md)

## Informally uses

- [A blue triangle borders at most one bad two-diagonal quadrangle](blue-triangles-at-most-one-bad-quadrangle.md), which supplies the one-neighbour hypothesis outside the failed Fano case.

## Expansion

Claim 7 starts with charge $2$ after Step 1. The hypothesis on triangles enters at the shared endpoint of two consecutive edges of $f$ bordering bad $2$-quadrangles: a bad triangle there would border both quadrangles, which is excluded by the hypothesis (Claim 3 in the authors' version). The published proof splits the losses of $1/4$ per neighbour in Step 2 and $1/4$ per paid triangle in Step 3 as follows:

- If all five edges border bad $2$-quadrangles, none of the vertices can contribute a Step 3 payment. The charge after Step 3 is $3/4$.
- If the pentagon pays five bad triangles, it borders at most two bad $2$-quadrangles. The charge after Step 3 is at least $1/4$.
- In the remaining cases there are at most four payments in each step. The charge after Step 3 is at least $0$.

Derived here, not stated by the cited sources: In the Step 3 count, check the local picture of Fig. 5(c): at a common-edge endpoint of a bad $2$-quadrangle only two blue circles meet, so at most one triangle across that corner can receive charge from $f$. With five paid triangles all five vertices must therefore be used, so no two edges bordering bad $2$-quadrangles can be consecutive on the five-edge cycle. The proof does not require the stronger impossibility mentioned on p. 12.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, Theorem 3 (p. 6) and §2 (no digons, p. 7; Steps 1–3 and Figs. 5 and 7, pp. 9–11; the final paragraph of the proof of Claim 7, p. 12).
