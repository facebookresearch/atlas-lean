# Charges in the blue arrangement through Step 3

Let $A$ and $B$ be finite disjoint nonempty sets of red and blue great circles, respectively, on the same sphere, with $|A|\ge3$. Suppose the ordinary vertices of $A\cup B$ are exactly the pairwise red intersections. Work in the arrangement of $B$. A vertex is a **bad crossing** if exactly two blue circles pass through it, and a **good crossing** if a red circle and at least three blue circles pass through it. A **red diagonal** is the portion of a red circle crossing a blue face between two of its vertices. An **$r$-quadrangle** is a blue quadrangle face with $r$ red diagonals. A $2$-quadrangle is **good** if it has a good crossing as a vertex and **bad** otherwise. A **bad triangle** is a blue triangle adjacent to a bad $2$-quadrangle.

For the charge transfers, assume $|B|\ge2$, that the blue arrangement has no digon faces, and that each bad triangle has only one adjacent bad $2$-quadrangle. Start with charge $k-3$ at a blue face of size $k$ and at a vertex on $k$ blue circles. Define the charges $\operatorname{ch}_i$ immediately after the following steps, in order:

1. At each bad crossing, take $1/2$ from each of the two incident faces crossed by the red circle through that vertex, and give it to the crossing.
2. For each bad $2$-quadrangle, transfer $1/4$ to it from each of its four edge neighbours.
3. For each bad triangle $t$ with bad $2$-quadrangle neighbour $d$, take $1/4$ from each face with at least five edges that shares a vertex with $t$ and an edge with $d$, and give it to $t$.

An **evil triangle** is a bad triangle that receives no charge in Step 3.

## Depends on

- [Spherical great-circle arrangements](../great-circle-arrangements.md)

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, §2 (p. 7, initial charge and bad crossings; pp. 9–12, Steps 1–3 and Fig. 5, good crossings, the face types, and the definition of evil triangles immediately before Step 4).
