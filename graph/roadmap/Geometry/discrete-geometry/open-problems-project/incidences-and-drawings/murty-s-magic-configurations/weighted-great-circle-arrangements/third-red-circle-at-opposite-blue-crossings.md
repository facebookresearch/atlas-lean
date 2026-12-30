# The third red circle through the two opposite-side crossings

Let $A$ and $B$ be disjoint, nonempty finite sets of great circles on the unit sphere, coloured red and blue respectively, with $|A|\ge 3$. A vertex is a point on at least two circles, and it is ordinary if it lies on exactly two. Suppose the ordinary vertices of $A\cup B$ are exactly the intersections of distinct red circles. Give each circle a positive weight so that the weights through each vertex of $A\cup B$ sum to $1$.

Let $d$ be a quadrangle face of the blue arrangement with exactly two blue circles at each corner. Write $s_1,s_2,s_3,s_4$ for the blue circles supporting its edges in counterclockwise order. Let $x_i$ be the corner on $s_i$ and $s_{i+1}$, with $s_5=s_1$. Suppose $d$ shares its edges on $s_1$ and $s_3$ with triangular faces $t_1$ and $t_2$, respectively.

Let $r_1$ and $r_2$ be red circles through $x_1,x_3$ and $x_2,x_4$, respectively. For any $r_3\in A\setminus\{r_1,r_2\}$, both antipodal pairs where opposite side circles meet lie on $r_3$:

$$
s_1\cap s_3\subseteq r_3,\qquad s_2\cap s_4\subseteq r_3.
$$

## Depends on

- [Spherical great-circle arrangements](great-circle-arrangements.md)

## Proof depends on

- [Excluding extra circles at a blue quadrangle with two red diagonals](blue-quadrangle-circle-exhaustion.md)
- [Intersections on blue circles are vertices of the blue arrangement](blue-circles-cross-only-at-blue-vertices.md)

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), *Discrete & Computational Geometry* **39** (2008), 3–16, Theorem 3 (p. 6), §2 (p. 7, crossings on blue circles), and Claim 4 and Fig. 4 (p. 8), from the choice of $r_3$ in the second paragraph of the proof to the last paragraph on the crossing missing from the figure (not read; unverified).
