# Nonnegative charge on zero-diagonal blue pentagons after Step 3

Let $A$ and $B$ be finite disjoint sets of red and blue great circles on a unit sphere, with $|A|\ge 3$ and $|B|\ge 2$. Assume that the ordinary vertices of $A\cup B$ (points on exactly two circles of $A\cup B$) are exactly the intersections of pairs of distinct red circles. The circles have positive weights summing to $1$ at each vertex of $A\cup B$. Use the blue arrangement, with no digon faces, and assume that each bad triangle (a triangle sharing an edge with a bad $2$-quadrangle) has exactly one such neighbour. A red diagonal of a blue face is an arc of a red circle crossing the interior of that face between two of its vertices, an $r$-face has $r$ of them, and a bad $2$-quadrangle is a quadrangle with two red diagonals and no vertex where a red circle meets at least three blue circles. Write $\operatorname{ch}_i$ for the charge after Step $i$ of the blue discharging rule.

Let $f$ be a blue pentagon with no red diagonal, so $\operatorname{ch}_1(f)=2$. If $f$ shares two adjacent edges with bad $2$-quadrangles $d_1$ and $d_2$, the vertex common to those two edges is not a vertex of a bad triangle: such a triangle would share an edge with both $d_1$ and $d_2$, and each bad triangle has only one bad $2$-quadrangle neighbour. Hence:

- if $f$ is adjacent to five bad $2$-quadrangles, it pays no bad triangle in Step 3 and $\operatorname{ch}_3(f)=3/4$;
- if $f$ pays five bad triangles in Step 3, it is adjacent to at most two bad $2$-quadrangles and $\operatorname{ch}_3(f)\ge 1/4$;
- otherwise $f$ is adjacent to at most four bad $2$-quadrangles and pays at most four bad triangles, so $\operatorname{ch}_3(f)\ge 0$.

## Depends on

- [Spherical great-circle arrangements](../great-circle-arrangements.md)
- [Charges in the blue arrangement through Step 3](blue-arrangement-charge-transfers.md)

## Proof depends on

- [Step 1 charge bound for blue faces with red diagonals](blue-face-charge-bound-after-step-one.md)

## Informally uses

- [A blue triangle borders at most one bad two-diagonal quadrangle](blue-triangles-at-most-one-bad-quadrangle.md), which supplies the one-neighbour hypothesis.

## Remarks

The source's bound in the last case is deliberately loose: it writes of the argument that it "is far from being tight, yet it suffices for our needs" (authors' version, p. 8).

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, Claim 7 and its proof (pp. 11–12), the case of a $0$-pentagon, with the restriction on the bad $2$-quadrangle neighbours of a triangle stated before Step 3 (p. 11). Read in the authors' version dated 27 February 2007, <https://page.mi.fu-berlin.de/rote/Papers/pdf/There+are+not+too+many+magic+configurations.pdf>, p. 8, Claim 4 and its proof, and p. 7 for the Step 2 and Step 3 rules and Claim 3; the published numbering and text were not checked.
