# Odd reflection of the discrete Dirichlet Green function on a doubled graph

Let $P$ be a finite Temperleyan polyomino of mesh $\varepsilon>0$. The vertices of its black-parity graph $B'_0(P)$ are the $B_0$ squares of $P$ together with the set $Y$ of exterior $B_0$ squares sharing an edge with a white square of $P$. Two vertices are joined when their centers are $2\varepsilon$ apart and their midpoint is the center of a white square in $P$. Let $V$ be the set of exposed black squares of $P$, let $a$ be a $B_0$ square in $P$, and ground $D=Y\cup(V\setminus\{a\})$.

Choose a nonempty subset $S\subseteq Y$. Form a doubled graph from $B'_0(P)$ and a disjoint isomorphic copy by identifying each $s\in S$ with its copy $s^*$ and making no other vertex identifications. Retain the edges from both copies, counting an edge with both endpoints in $S$ only once. Ground the vertices corresponding to $D\setminus S$ in both copies, and assume every component of the doubled graph meets this grounded set.

Write $G$ and $\widetilde G$ for the Dirichlet Green functions on the original and doubled graphs, respectively. For an ungrounded source, the Dirichlet Green function is zero on the grounded set and has Laplacian equal to the unit point mass at the source on the ungrounded vertices, with Laplacian $f(p)\mapsto\sum_{q\sim p}(f(p)-f(q))$. If $a^*$ denotes the vertex corresponding to $a$ in the second copy, then for every vertex $b$ in the original graph, viewed in the first copy on the right,

$$G(a,b)=\widetilde G(a,b)-\widetilde G(a^*,b).$$

## Depends on

- [Temperleyan polyominos and the marked boundary approximation](kenyon-temperleyan-polyomino-and-approximation.md)
- [Discrete Dirichlet Green-function formula for Kenyon’s coupling function](kenyon-discrete-dirichlet-green-dipole.md)

## Proof depends on

None.

## Sources

- R. Kenyon, "Conformal invariance of domino tiling", Ann. Probab. 28 (2000), 759–795, doi:10.1214/aop/1019160260, arXiv:math-ph/9910002v1, Section 5.3, proof of Corollary 19, p. 20 of the author version.
