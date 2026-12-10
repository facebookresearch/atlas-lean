# Bipartite graph of helping and evil pairs

Let $A$ and $B$ be finite disjoint sets of red and blue great circles on a unit sphere, with $|A|\ge 3$ and $|B|\ge 2$. Assume the ordinary vertices of $A\cup B$ (the points on exactly two circles of $A\cup B$) are exactly the intersections of pairs of red circles. Assume the blue arrangement has no digon faces and that every triangle adjacent to a bad $2$-quadrangle has exactly one such neighbour. A bad $2$-quadrangle has two red diagonals and no vertex incident to both a red circle and at least three blue circles. Use the helping pairs and evil pairs determined by Steps 1–3.

Define a finite simple bipartite graph $H$ with the helping pairs as one vertex class and the evil pairs as the other. For an evil pair $(\ell,d)$, consider the two edges of $d$ consecutive to its edge on $\ell$, one at each endpoint of that edge. For each face $f$ across one of those two edges, join $(\ell,d)$ to $(\ell,f)$ if $(\ell,f)$ is a helping pair. There are no other edges. The vertex classes include all pairs of the corresponding kind, even if a pair has no neighbour.

## Depends on

- [Spherical great-circle arrangements](../great-circle-arrangements.md)
- [Charges in the blue arrangement through Step 3](blue-arrangement-charge-transfers.md)
- [Helping pairs and evil pairs in the blue arrangement](helping-and-evil-pairs.md)

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, §2, conditions on the blue arrangement (pp. 6–7 and 11), Step 4 (pp. 12–13), and Fig. 8 (p. 12), where the two faces are labelled $f$ and $f'$.
