# Two bad quadrangle neighbours of a triangle leave only four blue circles

Let $A$ and $B$ be finite disjoint nonempty sets of red and blue great circles, respectively, on a unit sphere, with $|A|\ge 3$. Assume that the vertices of $A\cup B$ lying on exactly two circles are precisely the intersections of pairs of distinct red circles, and that the circles have positive weights summing to $1$ at each vertex of $A\cup B$.

Let $t$ be a triangular face of the blue arrangement sharing distinct edges with two distinct bad $2$-quadrangles $d_1,d_2$. A bad $2$-quadrangle is a quadrangle face with two red diagonals and no vertex on both a red circle and at least three blue circles. For $i=1,2$, let $s_i$ be the blue circle containing the edge shared with $d_i$, and let $s_3$ be the blue circle containing the third edge of $t$. Let $p$ be the common endpoint of the two shared edges. Suppose a red circle through $p$ meets $s_3$ at antipodal vertices $x_1$ of $d_1$ and $x_2$ of $d_2$. Then $B$ consists of $s_1,s_2,s_3$ and one further blue circle $s_4$ through $x_1$ and $x_2$.

## Depends on

- [Spherical great-circle arrangements](great-circle-arrangements.md)
- [Charges in the blue arrangement through Step 3](discharging-in-the-blue-arrangement/blue-arrangement-charge-transfers.md), for red diagonals and bad $2$-quadrangles only.

## Proof depends on

- [The common red diagonal of two bad neighbours meets the third side circle](red-diagonal-through-two-bad-quadrangles.md), for the location of the exit vertices in Fig. 7.

## Expansion

Derived here, not stated by the cited sources: Let $u_i$ be the endpoint of the edge shared by $t$ and $d_i$ on $s_3$. The edge of $t$ joins $u_1$ to $u_2$ on $s_3$, and the edge of $d_i$ on $s_3$ joins $u_i$ to $x_i$. These three edges make a semicircle from $x_1$ to $x_2$ with only two interior vertices, $u_1,u_2$. By antipodal symmetry its opposite semicircle has interior vertices $-u_1,-u_2$. Each of the three antipodal vertex pairs lies on exactly two blue circles: the points on the displayed semicircle belong to bad $2$-quadrangles and are on red diagonals. Any other blue circle must meet $s_3$ in one of these pairs; $s_1,s_2$ use the pairs of $u_1,u_2$, leaving exactly one other blue circle, through the pair $x_1,x_2$.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, Theorem 3 (p. 6), §2 (pp. 9–10, red diagonals and bad $2$-quadrangles), and §2 (p. 11, Fig. 7 and the sentence counting the blue circles before Step 3).
