# No path component has two evil endpoints

Let $A$ and $B$ be finite disjoint sets of red and blue great circles on a unit sphere, with $|A|\ge 3$ and $|B|\ge 2$. Assume the ordinary vertices of $A\cup B$ (the points on exactly two circles of $A\cup B$) are exactly the intersections of pairs of red circles. All circles have positive weights, with weight $1/2$ on the red circles and with the weights through each vertex of $A\cup B$ summing to $1$. Assume the blue arrangement has no digon faces, every bad triangle has exactly one adjacent bad $2$-quadrangle, and $A\cup B$ is not the sphere-dual of a failed Fano configuration.

In the bipartite graph $H$ of helping and evil pairs, no connected component is a path with both endpoints evil. In particular, the excluded pattern is an entire component, not an alternating subpath within a longer path or a cycle.

## Depends on

- [Spherical great-circle arrangements](../great-circle-arrangements.md)
- [Charges in the blue arrangement through Step 3](blue-arrangement-charge-transfers.md)
- [Sphere-dual of a failed Fano configuration](../sphere-dual-failed-fano-configuration.md)
- [Bipartite graph of helping and evil pairs](helping-evil-pair-graph.md)

## Proof depends on

- [Intersections on blue circles are vertices of the blue arrangement](../blue-circles-cross-only-at-blue-vertices.md)
- [The failed Fano dual from a blue quadrangle between two triangles](../failed-fano-dual-from-a-blue-quadrangle.md)
- [Degree bounds in the helping–evil pair graph](helping-evil-pair-degree-bounds.md)
- [Real projective space as a quotient of the unit sphere](../../../../../../../Topology/continua-infinite-dimensional/topology-of-infinite-dimensional-banach-and-hilb/projective-hilbert-space.md)
- [Cells of a real projective line arrangement](../triangles-in-arrangements-of-projective-lines/real-projective-line-arrangement-cells.md)
- [Levi's three-triangle bound for a projective line](../triangles-in-arrangements-of-projective-lines/levi-three-triangles-along-a-line.md)

## Expansion

In Step 4 the hypothetical component has evil vertices $(\ell,d_1),\ldots,(\ell,d_k)$, with $k\ge 2$. The intervening helping vertices are $(\ell,q_i)$ for $1\le i<k$, each adjacent to $(\ell,d_i)$ and $(\ell,d_{i+1})$. The paper uses a common blue circle $\ell'$ supporting the edges of all those quadrangles opposite their edges on $\ell$. At the two ends the other neighbouring faces $q_0,q_k$ are triangles incident to both circles. The paper counts the blue triangles along $\ell'$ as these two and their antipodes: across the $\ell'$ edges of the $q_i$ the facing cells have red diagonals, and across the $\ell'$ edges of the $d_i$ a triangle would activate Claim 4, using the evil triangle across the opposite edge on $\ell$. Break out the local continuation, the coverage of $\ell'$ by the strip and its antipodal image, and the red-diagonal obstruction shown in Fig. 9.

Derived here, not stated by the cited sources: make the incidence argument in Fig. 9 explicit using the two blue circles at each corner of a bad $2$-quadrangle. At the far endpoint of a shared transverse edge, the circle supporting the opposite edge of $d_i$ continues across that transverse edge. It is the opposite support of the next quadrangle, or the third side of the end triangle. Thus the consecutive edges on $\ell'$ run between its two intersections with $\ell$ on one side of $\ell$, covering that semicircle; its antipodal image covers the other. At a corner where a $q_i$ and a $d_j$ meet on $\ell'$, the red diagonal of $d_j$ continues into the opposite sector, in the face across the edge of $q_i$ on $\ell'$. That face cannot be triangular.

Derived here, not stated by the cited sources: the sphere-to-projective identification projects every circle of $A\cup B$ to a line, as the paper says, but the arrangement for Levi's bound must be the one formed by the images of the **blue circles only**. The triangle count is for that arrangement, not for a subdivision by the red lines. The blue images do not all pass through one point: concurrency would give a common antipodal pair on the sphere and only digon faces. With at least two circles and no digons, there are therefore at least three distinct projective blue lines. A blue face is a chamber specified by strict signs with respect to the blue planes, and its antipode has the opposite signs. The quotient identifies just these two chambers. It also preserves the sides of each chamber: a closed chamber could contain two antipodal points only if every blue circle contained both. Hence each antipodal pair of spherical blue triangles gives one projective blue triangle and the incidence with $\ell'$ is preserved. The count above would give at most two triangles on the image of $\ell'$, contrary to Levi's bound of three.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, §2, Claim 4 (p. 8), the path obstruction and the appeal to Levi's theorem in Step 4 (p. 13), and Fig. 9 (p. 14).
