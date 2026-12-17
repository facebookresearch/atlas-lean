# Markov’s five-dimensional handle construction

Let $P=\langle g_1,\ldots,g_k\mid r_1,\ldots,r_l\rangle$ be a finite group presentation. For each integer $a\ge 1$, write $D^a=[-1,1]^a$ for the polyhedral ball and $S^{a-1}=\partial D^a$ for its boundary. Use piecewise-linear (PL) gluing: the attaching maps are affine on the simplices of suitable triangulations. A five-dimensional handle of index $i$, for $i=1,2$, is a copy of $D^i\times D^{5-i}$ glued to the current boundary along $S^{i-1}\times D^{5-i}$.

Start with $D^5\subset\mathbb R^5$ and attach $k$ pairwise disjoint PL 1-handles embedded in $\mathbb R^5$. Each meets the original ball exactly in its two attaching 4-balls in $\partial D^5$, and all $2k$ attaching balls are disjoint. Write $V$ for the resulting PL submanifold of $\mathbb R^5$. Choose a basepoint $x$ inside the original ball. For $1\le i\le k$, fix an orientation on the core $D^1\times\{0\}$ of the $i$th 1-handle and read $g_i$ as the loop that follows that core in the chosen direction, with paths in the original ball joining its ends to $x$. Here $\pi_1(X,x)$ is the group of loops in $X$ based at $x$, modulo homotopy fixing $x$, with multiplication by concatenation. For $1\le j\le l$, choose pairwise disjoint oriented PL circles $\gamma_j$ in $\partial V$ whose classes in $\pi_1(V,x)$ are conjugate to the corresponding relators $r_j$ when based using paths from $x$.

For each $j$, choose a PL product embedding $e_j:D^2\times D^3\to\mathbb R^5$ whose zero section $e_j(D^2\times\{0\})$ is a spanning disk for $\gamma_j$, with $e_j(S^1\times\{0\})=\gamma_j$. Require $e_j(S^1\times D^3)$ to lie in $\partial V$ and the product to extend to the exterior of $V$ next to this attaching region: for some $0<t_j<1$, $e_j((D^2\setminus t_jD^2)\times D^3)\cap V=e_j(S^1\times D^3)$. Choose the attaching regions $e_j(S^1\times D^3)$ pairwise disjoint. The restriction of $e_j$ to $S^1\times D^3$ gives the zero framing: its product parametrization extends across the spanning disk. Attach the $l$ relator 2-handles by these restrictions to obtain $N_P$.

Choose $k$ pairwise disjoint PL coordinate 4-balls in $\partial N_P$, each parametrized by $D^2\times D^2$ in a PL coordinate chart. In each chart take the circle $(\tfrac12 S^1)\times\{0\}$, which bounds the locally flat disk $(\tfrac12 D^2)\times\{0\}$ there. Parametrize an annular neighborhood of $\tfrac12 S^1$ in the interior of the first disk by $S^1\times[-1,1]$, taking its middle circle to $\tfrac12 S^1$. The product of this parametrization with the second disk gives the zero-framed attaching neighborhood, since $[-1,1]\times D^2=D^3$. Attach one 2-handle in each of these disjoint neighborhoods and denote the resulting manifold by $W_P$.

## Depends on

- [Finite group presentation](finite-group-presentation.md)
- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)

## Proof depends on

None.

## Sources

- Cameron McA. Gordon, “On the homeomorphism problem for 4-manifolds,” New Zealand Journal of Mathematics 52 (2022), doi:10.53733/205, arXiv:2106.06006v1, Section 3, construction before Lemma 3.1, pp. 3–4.
