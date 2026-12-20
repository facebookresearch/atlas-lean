# Spielman–Teng theorem: nearly-linear time solver for graph Laplacian linear systems

Consistent linear systems in graph Laplacians and symmetric diagonally dominant (SDD) matrices can be solved to relative energy-norm accuracy $\varepsilon$ in nearly-linear time $\tilde{O}(m \log(1/\varepsilon))$, where $m$ counts the rows and the nonzero entries of the matrix.

**Theorem (Spielman and Teng, 2004/2014).** Let $L \in \mathbb{R}^{n \times n}$ be the Laplacian matrix of an undirected connected graph $G = (V, E, w)$ with $n \ge 2$ vertices, $m$ edges, and positive edge weights $w : E \to \mathbb{R}_{>0}$, let $b \in \mathbb{R}^n$ satisfy $b \perp \mathbf{1}$, and let $\varepsilon \in (0, 1/2]$. Then there exists a randomized algorithm that outputs a vector $\tilde{x} \in \mathbb{R}^n$ satisfying

$$
\|\tilde{x} - L^+ b\|_L \le \varepsilon \|L^+ b\|_L
$$

(where $L^+$ is the Moore–Penrose pseudoinverse and $\|y\|_L = \sqrt{y^\top L y}$) in expected time $O\!\left(m \log^{c} n \cdot \log(1/\varepsilon)\right)$ for a universal constant $c > 0$. The same bound holds for any symmetric diagonally dominant matrix $A$ with nonnegative diagonal and any $b$ in the range of $A$, with $A$ in place of $L$ and $n + \mathrm{nnz}(A)$ in place of $m$, where $\mathrm{nnz}(A)$ is the number of nonzero entries, by reduction to a graph Laplacian. The term $n$ is needed because the output has $n$ coordinates, also where $A$ has a zero row.

## Depends on

- [Weighted Laplacian of a multigraph](../graph-laplacians-and-cheeger-s-inequality/laplacian.md)
- [Laplacian quadratic form](../graph-laplacians-and-cheeger-s-inequality/dot-product-mul-vec-laplacian.md)
- [Pseudoinverse of a linear map](../../../../LinearAlgebra/matrix-decompositions/generalized-inverses-and-least-squares/pseudoinverse/moore-penrose-pseudoinverse.md)

## Proof depends on

- [Spectral approximation of graphs](spectral-approximation-of-graphs.md)
- [Convergence of preconditioned conjugate gradients](../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/conjugate-gradient-method/convergence-of-preconditioned-conjugate-gradients.md)

## Expansion

Formalize low-stretch spanning trees and ultra-sparsifiers, spectral approximation ([Spectral approximation of graphs](spectral-approximation-of-graphs.md)), and preconditioned Chebyshev / conjugate-gradient iteration ([Convergence of preconditioned conjugate gradients](../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/conjugate-gradient-method/convergence-of-preconditioned-conjugate-gradients.md)). Build the Spielman–Teng recursive solver: (1) construct an ultra-sparsifier $H$ of $G$ (a low-stretch spanning tree augmented with $O(m / k)$ edges) satisfying $L_G \preceq L_H \preceq \tilde{O}(k) L_G$; (2) eliminate degree-1 and degree-2 vertices in $H$ via exact Schur complement reduction to shrink vertex and edge counts by a constant factor; and (3) solve $L_H$-preconditioned systems recursively inside preconditioned Chebyshev iteration to achieve total work $\tilde{O}(m \log(1/\varepsilon))$.

## Sources

- D. A. Spielman and S.-H. Teng, "Nearly linear time algorithms for preconditioning and solving symmetric, diagonally dominant linear systems", *SIAM Journal on Matrix Analysis and Applications* 35(3) (2014), 835–885.
- D. A. Spielman and S.-H. Teng, "Nearly-linear time algorithms for graph partitioning, graph sparsification, and solving linear systems", *Proceedings of the 36th Annual ACM Symposium on Theory of Computing (STOC 2004)*, 81–90.
