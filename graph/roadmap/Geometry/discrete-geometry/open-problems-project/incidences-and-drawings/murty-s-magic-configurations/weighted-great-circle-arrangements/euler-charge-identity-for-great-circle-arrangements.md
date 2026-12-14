# Euler charge identity for a spherical great-circle arrangement

Let $A$ and $B$ be finite disjoint sets of red and blue great circles on a unit sphere, with $|A|\ge3$ and $|B|\ge2$. Suppose the ordinary vertices of $A\cup B$ (points on exactly two circles) are precisely the pairwise red intersections, and the circles have positive weights summing to $1$ at each vertex of $A\cup B$. In the arrangement of $B$, for $k\ge 2$ let $f_k$ be the number of faces with $k$ edges and $t_k$ the number of vertices through which exactly $k$ blue circles pass. Then

$$\sum_{k\ge2}(k-3)f_k+\sum_{k\ge2}(k-3)t_k=-6.$$

This is the total charge when a face of size $k$ and a vertex incident to $k$ circles each have initial charge $k-3$.

## Depends on

- [Spherical great-circle arrangements](great-circle-arrangements.md)

## Proof depends on

- [Euler's formula for graphs drawn on the sphere](euler-formula-for-spherical-multigraphs.md)
- [Face-side count for a spherical drawing](face-side-count-for-spherical-drawings.md)

## Proof sketch

If every blue circle passes through one antipodal pair of points, the arrangement of $n\ge2$ blue circles has two vertices, each on all $n$ circles, $2n$ edges and $2n$ digons, so the charge is $-2n + 2(n-3) = -6$. Otherwise let $v$, $e$ and $f$ be the numbers of vertices, edges and faces of the arrangement of $B$. Sorting the vertices by multiplicity and the faces by size gives $\sum_k t_k = v$ and $\sum_k f_k = f$. A vertex through which $k$ circles pass is an endpoint of $2k$ edges, since each of the $k$ circles leaves it in two directions and consecutive vertices along a circle bound an edge; every edge has two endpoints, so $\sum_k 2k\,t_k = 2e$, that is, $\sum_k k\,t_k = e$.

The vertices and edges form a connected simple graph drawn crossing-free. It is connected because any two circles meet. It has no loops because each circle carries at least two vertices. Two edges with the same endpoints join an antipodal pair, since two distinct great circles meet only in antipodal points and the vertices on each circle come in antipodal pairs; so no two edges share both endpoints, because a circle that misses an antipodal vertex pair crosses each semicircle between them. Each edge has different faces on its two sides, because its circle separates them, so each face of size $k$ has $k$ edge sides and the [face-side count for a spherical drawing](face-side-count-for-spherical-drawings.md) gives $\sum_k k\,f_k = 2e$. Hence

$$
\sum_{k\ge2}(k-3)f_k+\sum_{k\ge2}(k-3)t_k = (2e - 3f) + (e - 3v) = -3\,(v - e + f) = -6 ,
$$

by [Euler's formula for graphs drawn on the sphere](euler-formula-for-spherical-multigraphs.md), applied to this connected crossing-free drawing.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, §2 (p. 7), the charge equation and the paragraph preceding it.
