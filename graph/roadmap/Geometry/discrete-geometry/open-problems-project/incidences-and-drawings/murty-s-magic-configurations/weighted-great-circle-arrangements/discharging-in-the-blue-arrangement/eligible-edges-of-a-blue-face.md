# Edges of a blue face with no red diagonal at either end

Let $A$ and $B$ be finite disjoint sets of red and blue great circles on a unit sphere, with $|A|\ge 3$ and $|B|\ge 2$. Assume that the ordinary vertices of $A\cup B$ (points on exactly two circles of $A\cup B$) are exactly the intersections of pairs of distinct red circles. The circles have positive weights summing to $1$ at each vertex of $A\cup B$. Use the blue arrangement, with no digon faces, and assume that each bad triangle (a triangle sharing an edge with a bad $2$-quadrangle) has exactly one such neighbour. A red diagonal of a blue face is an arc of a red circle crossing the interior of that face between two of its vertices, an $r$-face has $r$ of them, and a bad $2$-quadrangle is a quadrangle with two red diagonals and no vertex where a red circle meets at least three blue circles. Write $\operatorname{ch}_i$ for the charge after Step $i$ of the blue discharging rule.

Let $f$ be a blue face with $k$ edges and $r$ red diagonals. Then $f$ has exactly $k-2r$ vertices that are not incident to a red diagonal of $f$, so at most $k-2r$ edges of $f$ have neither endpoint incident to one. Consequently $f$ is adjacent to at most $k-2r$ bad $2$-quadrangles, since a face across an edge from a bad $2$-quadrangle has no red diagonal at either endpoint of that edge, and in Step 3 the face $f$ gives $1/4$ to at most $k-2r$ bad triangles.

## Depends on

- [Spherical great-circle arrangements](../great-circle-arrangements.md)
- [Charges in the blue arrangement through Step 3](blue-arrangement-charge-transfers.md)

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, Claim 7 and its proof (pp. 11–12), the counting of vertices and edges free of red diagonals; the Step 2 rule (p. 11). Read in the authors' version dated 27 February 2007, <https://page.mi.fu-berlin.de/rote/Papers/pdf/There+are+not+too+many+magic+configurations.pdf>, p. 8, Claim 4 and its proof, and p. 7 for the Step 2 and Step 3 rules and Claim 3; the published numbering and text were not checked.
