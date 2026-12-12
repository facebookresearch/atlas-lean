# Euler charge of a spherical great-circle arrangement

Let $A$ and $B$ be finite disjoint sets of red and blue great circles on a unit sphere, with $|A|\ge3$ and $|B|\ge2$. Suppose the ordinary vertices of $A\cup B$ (points on exactly two circles) are precisely the pairwise red intersections, and the circles have positive weights summing to $1$ at each vertex of $A\cup B$. In the arrangement of $B$, for $k\ge 2$ let $f_k$ be the number of faces with $k$ edges and $t_k$ the number of vertices through which exactly $k$ blue circles pass. Then

$$\sum_{k\ge2}(k-3)f_k+\sum_{k\ge2}(k-3)t_k=-6.$$

This is the total charge when a face of size $k$ and a vertex incident to $k$ circles each have initial charge $k-3$.

## Depends on

- [Spherical great-circle arrangements](great-circle-arrangements.md)

## Proof depends on

- [Euler's formula for graphs drawn on the sphere](euler-formula-for-spherical-multigraphs.md)
- [Incidence counts in a spherical great-circle arrangement](incidence-counts-in-great-circle-arrangements.md)

## Proof sketch

The blue circles form a spherical great-circle arrangement in their own right, so the
[incidence counts in a spherical great-circle arrangement](incidence-counts-in-great-circle-arrangements.md)
apply to it: with $v$, $e$ and $f$ its numbers of vertices, edges and faces,
$\sum_k t_k = v$, $\sum_k k\,t_k = e$, $\sum_k f_k = f$ and $\sum_k k\,f_k = 2e$. Hence

$$
\sum_{k\ge2}(k-3)f_k+\sum_{k\ge2}(k-3)t_k = (2e - 3f) + (e - 3v) = -3\,(v - e + f) = -6 ,
$$

by [Euler's formula for graphs drawn on the sphere](euler-formula-for-spherical-multigraphs.md),
applied to the arrangement's vertices and edges, which form a connected crossing-free drawing
once there are at least two blue circles.

## Remarks

The same computation in the projective plane, where Euler's formula reads $f_0-f_1+f_2=1$, is
[Melchior's charge identity](melchior-charge-identity-for-projective-lines.md), whose value is
$3$; the sphere is the double cover of the projective plane, which is why the total here is
$-6$ rather than $-3$ with the signs of the page's charges.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, §2 (p. 7), the charge equation and the paragraph preceding it.
