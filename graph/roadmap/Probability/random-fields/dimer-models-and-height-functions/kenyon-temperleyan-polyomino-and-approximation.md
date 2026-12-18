# Temperleyan polyominos and the marked boundary approximation

For mesh $\varepsilon>0$, use square centers $\varepsilon(x+iy)$ with $x,y\in\mathbb Z$. The four classes $W_0,W_1,B_0,B_1$ correspond to $(x,y)$ modulo $2$ equal to $(0,0),(1,1),(1,0),(0,1)$, respectively. The white classes are $W_0,W_1$ and the black classes are $B_0,B_1$. At a convex or concave corner of a polyomino boundary, its corner square is the square containing the interior angle bisector. A polyomino is even in this convention if all its corner squares belong to $B_1$.

A Temperleyan polyomino is obtained from an even polyomino by removing a black square $d_0$ adjacent to the outer boundary and, for each inner boundary component, adding a black square $d_j$ adjacent to one edge of that component and bordering just one original square. The removed square is in $B_1$ and the added squares are in $B_0$. The interior dual graph has one vertex for each remaining square and edges between side-sharing squares; the added squares $d_j$ ($j\ge1$) are the exposed squares, and their sites are the exposed vertices of the interior dual. For a simply connected region there are no added squares, and the removed square is the root.

For a bounded smooth Jordan domain $U$ with a marked root point $b\in\partial U$, the marked approximations here use simply connected Temperleyan polyominos $P_\varepsilon$ with boundaries within $O(\varepsilon)$ of $\partial U$. The counterclockwise lattice boundary locally points into the same half-space as the nearby oriented tangent of $\partial U$, and the removed root $d_0^\varepsilon$ is within $O(\varepsilon)$ of $b$.

## Depends on

- [Dimer configuration and partition function on a finite weighted graph](dimer-configuration-and-partition-function.md)

## Proof depends on

None.

## Sources

- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, [author version, arXiv:math-ph/9910002v1](https://arxiv.org/pdf/math-ph/9910002v1), §2.1, Fig. 2, pp. 4–6, and §5.3, p. 14.
- R. Kenyon, [*Dominos and the Gaussian free field*](https://doi.org/10.1214/aop/1015345599), Ann. Probab. 29 (2001), 1128–1137, [author version, arXiv:math-ph/0002027v1](https://arxiv.org/pdf/math-ph/0002027v1), §2.1, pp. 3–4, for the simply connected removed-root construction and boundary approximation. That paper indexes squares by lower-left corners; the parity labels above use the 2000 center convention.
