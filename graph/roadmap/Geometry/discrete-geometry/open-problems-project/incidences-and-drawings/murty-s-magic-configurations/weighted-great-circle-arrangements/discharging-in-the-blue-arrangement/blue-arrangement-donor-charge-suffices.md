# Donor charge suffices for all evil triangles

Let $A$ and $B$ be finite disjoint sets of red and blue great circles on a unit sphere, with $|A|\ge 3$ and $|B|\ge 2$. Assume the ordinary vertices of $A\cup B$ (the points on exactly two circles of $A\cup B$) are exactly the intersections of pairs of red circles. All circles have positive weights, with weight $1/2$ on the red circles and with the weights through each vertex of $A\cup B$ summing to $1$. Assume the blue arrangement has no digon faces, every bad triangle has exactly one adjacent bad $2$-quadrangle, and $A\cup B$ is not the sphere-dual of a failed Fano configuration.

After Steps 1–3, charge can be transferred from the blue quadrangles with no red diagonals to give exactly $1/4$ to each evil triangle (a bad triangle that received nothing in Step 3), leaving all blue faces and vertices with nonnegative charge. Only the donor quadrangles and the evil triangles change charge in this transfer. If there are no evil triangles, no transfers are needed.

## Depends on

- [Spherical great-circle arrangements](../great-circle-arrangements.md)
- [Charges in the blue arrangement through Step 3](blue-arrangement-charge-transfers.md)
- [Sphere-dual of a failed Fano configuration](../sphere-dual-failed-fano-configuration.md)

## Proof depends on

- [Exactly the evil triangles have negative charge before Step 4](blue-arrangement-charge-before-step-four.md)
- [Nonnegative quadrangle charges after Step 2](nonnegative-charge-on-blue-quadrangles.md), for the exact charge remaining on quadrangles with no red diagonals.
- [Helping pairs and evil pairs in the blue arrangement](helping-and-evil-pairs.md)
- [Bipartite graph of helping and evil pairs](helping-evil-pair-graph.md)
- [Degree bounds in the helping–evil pair graph](helping-evil-pair-degree-bounds.md)
- [No path component has two evil endpoints](no-helping-evil-path-with-two-evil-ends.md)

## Expansion

Step 4 assigns one available quarter from a donor quadrangle to each helping pair it supplies. For a $0$-quadrangle $q$, let $E_q$ be its edges that do not belong to bad $2$-quadrangles. The paper gives the remaining charge as $|E_q|/4$: $q$ starts with charge $1$, pays $1/4$ for each edge not in $E_q$ in Step 2, and pays nothing in Steps 1 and 3. The paper counts the total supply, with no requirement that transfers follow edges of $H$.

Derived here, not stated by the cited sources: distinct edges in $E_q$ have distinct supporting circles, so they give distinct helping pairs. A spherical blue face lies on a fixed side of every blue circle, and its closure meets any one of them in a single convex arc or less (no closed face contains an antipodal pair, since the circles are not concurrent). Each evil triangle determines an evil pair by its unique adjacent bad $2$-quadrangle and the blue circle supporting the shared edge. Conversely that circle specifies one edge of the quadrangle and thus the triangle across it.

Derived here, not stated by the cited sources: expand the component count as follows. By the degree bounds, a component containing an evil pair is a nontrivial alternating path or an even alternating cycle. A cycle and a path with endpoints in different classes have equal numbers of the two kinds of pair. A path with two helping endpoints has one more helping pair, and an isolated helping pair also increases the supply. The only deficient case is a path with two evil endpoints, which is excluded. Thus there are at least as many available quarters as deficits of $1/4$.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, §2, Table 1 (p. 7), Steps 1–3 (pp. 9–12), and Step 4 (pp. 12–13), including Fig. 8 (p. 12) and Fig. 9 (p. 14) for the degree and path arguments.
