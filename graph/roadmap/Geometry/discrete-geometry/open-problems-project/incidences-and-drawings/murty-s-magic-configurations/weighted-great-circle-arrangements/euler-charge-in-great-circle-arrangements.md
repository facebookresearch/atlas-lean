# Euler charge of a spherical great-circle arrangement

Let $A$ and $B$ be finite disjoint sets of red and blue great circles on a unit sphere, with $|A|\ge3$ and $|B|\ge2$. Suppose the ordinary vertices of $A\cup B$ (points on exactly two circles) are precisely the pairwise red intersections, and the circles have positive weights summing to $1$ at each vertex of $A\cup B$. In the arrangement of $B$, for $k\ge 2$ let $f_k$ be the number of faces with $k$ edges and $t_k$ the number of vertices through which exactly $k$ blue circles pass. Then

$$\sum_{k\ge2}(k-3)f_k+\sum_{k\ge2}(k-3)t_k=-6.$$

This is the total charge when a face of size $k$ and a vertex incident to $k$ circles each have initial charge $k-3$.

## Depends on

- [Spherical great-circle arrangements](great-circle-arrangements.md)

## Proof depends on

- [Euler's formula for graphs drawn on the sphere](euler-formula-for-spherical-multigraphs.md)

## Expansion

Record the edge counts with the correct multiplicity conventions: the face-side count counts each boundary edge from both sides, whereas a vertex on $k$ circles has $2k$ incident edge ends. Link the incidence counts that let Euler's formula yield the stated total charge.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, §2 (p. 7), the charge equation and the paragraph preceding it.
