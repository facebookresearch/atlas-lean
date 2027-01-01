# Degree bounds in the helping–evil pair graph

Let $A$ and $B$ be finite disjoint sets of red and blue great circles on a unit sphere, with $|A|\ge 3$ and $|B|\ge 2$. Assume the ordinary vertices of $A\cup B$ (the points on exactly two circles of $A\cup B$) are exactly the intersections of pairs of red circles. All circles have positive weights, with weight $1/2$ on the red circles and with the weights through each vertex of $A\cup B$ summing to $1$. Assume the blue arrangement has no digon faces, every bad triangle has exactly one adjacent bad $2$-quadrangle, and $A\cup B$ is not the sphere-dual of a failed Fano configuration.

In the bipartite graph $H$ of helping and evil pairs, every evil pair has degree $1$ or $2$, and every helping pair has degree at most $2$ (possibly $0$).

## Depends on

- [Spherical great-circle arrangements](../great-circle-arrangements.md)
- [Charges in the blue arrangement through Step 3](blue-arrangement-charge-transfers.md)
- [Sphere-dual of a failed Fano configuration](../sphere-dual-failed-fano-configuration.md)
- [Bipartite graph of helping and evil pairs](helping-evil-pair-graph.md)

## Proof depends on

- [Intersections on blue circles are vertices of the blue arrangement](../blue-circles-cross-only-at-blue-vertices.md)
- [The failed Fano dual from a blue quadrangle between two triangles](../failed-fano-dual-from-a-blue-quadrangle.md)

## Expansion

Step 4 uses the two faces $f,f'$ of Fig. 8, one at each endpoint of the edge shared by the evil triangle $t$ and its bad $2$-quadrangle $d$ on $\ell$. They are triangles or $0$-quadrangles: a face of size at least five there would have paid $t$ in Step 3, and the ends of the edge shared with $d$ cannot be endpoints of red diagonals in that face (Step 2). The edges of $f,f'$ on $\ell$ cannot bound a bad $2$-quadrangle, because the triangle opposite $d$ across $\ell$ has no other bad $2$-quadrangle neighbour. If both faces are triangles, they neighbour $d$ on opposite edges, so Claim 4 gives the excluded configuration. Every $0$-quadrangle among the two faces therefore contributes a helping neighbour, and at least one does.

Derived here, not stated by the cited sources: each of the four corners of $d$ is an endpoint of a red diagonal and therefore lies on exactly two blue circles (a third would make it a good crossing). The two blue circles at a corner on $\ell$ give four sectors. The common edge with $f$ or $f'$ continues through that corner to an edge of $t$, so the face across $\ell$ from $f$ or $f'$ is also an edge neighbour of $t$. A quadrangle with no red diagonal endpoints on the edge it shares with $d$ cannot have a red diagonal at all: its two other vertices are adjacent. For the helping-side bound, the crossing of the two blue circles also shows that a neighbour of $(\ell,q)$ is across one of the two edges of $q$ consecutive to its edge on $\ell$. Each edge has at most one face across it.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, §2, Claim 4 (p. 8), Steps 2–3 (pp. 10–11) and the degree bounds in Step 4 (p. 13; Fig. 8 on p. 12).
