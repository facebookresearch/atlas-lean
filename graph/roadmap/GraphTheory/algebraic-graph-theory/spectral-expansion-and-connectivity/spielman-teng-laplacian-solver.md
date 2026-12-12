# Spielman–Teng theorem: nearly-linear time solver for graph Laplacian linear systems

Linear systems in graph Laplacians and symmetric diagonally dominant (SDD) matrices can be solved to relative energy-norm accuracy $\varepsilon$ in nearly-linear time $\tilde{O}(m \log(1/\varepsilon))$.

**Theorem (Spielman and Teng, 2004/2014).** Let $L \in \mathbb{R}^{n \times n}$ be the Laplacian matrix of an undirected connected graph $G = (V, E, w)$ with $n$ vertices, $m$ edges, and positive edge weights $w : E \to \mathbb{R}_{>0}$, let $b \in \mathbb{R}^n$ satisfy $b \perp \mathbf{1}$, and let $\varepsilon \in (0, 1)$. Then there exists a randomized algorithm that outputs a vector $\tilde{x} \in \mathbb{R}^n$ satisfying

$$
\|\tilde{x} - L^+ b\|_L \le \varepsilon \|L^+ b\|_L
$$

(where $\|y\|_L = \sqrt{y^\top L y}$) in expected time $O\!\left(m \log^{c} n \cdot \log(1/\varepsilon)\right)$ for a universal constant $c > 0$. The same bound holds for any symmetric diagonally dominant matrix $A$ by reduction to a graph Laplacian.

## Depends on

- [Laplacian quadratic form](../part-01/graph-laplacians-and-cheeger-s-inequality/dot-product-mul-vec-laplacian.md)

## Proof depends on

- [Laplacian quadratic form](../part-01/graph-laplacians-and-cheeger-s-inequality/dot-product-mul-vec-laplacian.md)
- [The grounded weighted Laplacian of an arc network is invertible](../part-01/graph-laplacians-and-cheeger-s-inequality/grounded-weighted-laplacian-is-unit.md)

## Expansion

Formalize graph Laplacians $L_G$, the $L$-norm $\|x\|_L$, spectral approximation ($A \preceq \kappa B$), low-stretch spanning trees (Elkin–Emek–Spielman–Teng / Abraham–Neiman), and preconditioned Chebyshev / Richardson / conjugate-gradient iteration. Build the Spielman–Teng (or streamlined Koutis–Miller–Peng / Kelner–Orecchia–Sidford–Zhu) recursive solver: (1) construct an ultra-sparsifier $H$ of $G$ (a low-stretch spanning tree augmented with $O(m / k)$ edges) satisfying $L_G \preceq L_H \preceq \tilde{O}(k) L_G$; (2) eliminate degree-1 and degree-2 vertices in $H$ via exact Cholesky / Schur complement reduction to shrink vertex and edge counts by a constant factor; and (3) solve $L_H$-preconditioned systems recursively inside preconditioned Chebyshev iteration to achieve total work $\tilde{O}(m \log(1/\varepsilon))$.

## Sources

- D. A. Spielman and S.-H. Teng, "Nearly linear time algorithms for preconditioning and solving symmetric, diagonally dominant linear systems", *SIAM Journal on Matrix Analysis and Applications* 35(3) (2014), 835–885 (conference version: *STOC 2004*, 81–90).
