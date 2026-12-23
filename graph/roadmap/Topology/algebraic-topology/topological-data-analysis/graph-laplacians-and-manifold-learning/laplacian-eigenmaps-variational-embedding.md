# Laplacian eigenmaps variational embedding theorem

Minimizing the weighted quadratic edge-length energy $\operatorname{tr}(Y^{\mathsf T} L Y)$ over $D$-orthonormal $k$-dimensional embeddings orthogonal to the constant vector is achieved by the bottom $k$ nontrivial generalized eigenvectors of $L y = \lambda D y$, generalizing Hall's spectral drawing to degree-normalized manifold embeddings.

Let $G = (V, W)$ be a finite connected weighted graph on $n = |V|$ vertices with symmetric weights $W_{ij} \ge 0$, strictly positive degrees $d_i = \sum_{j=1}^n W_{ij} > 0$, degree matrix $D = \operatorname{diag}(d_1, \dots, d_n)$, and [weighted Laplacian](../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/laplacian.md) $L = D - W$. Let $0 = \lambda_0 < \lambda_1 \le \lambda_2 \le \dots \le \lambda_{n-1}$ be the eigenvalues of the generalized eigenproblem $L y = \lambda D y$ (equivalently, of $L_{\mathrm{rw}} = D^{-1} L$ and $L_{\mathrm{sym}} = D^{-1/2} L D^{-1/2}$). For any dimension $1 \le k \le n - 1$, consider the Belkin–Niyogi Laplacian eigenmaps objective over embeddings $Y \in \mathbb{R}^{n \times k}$:

$$\min_{Y \in \mathbb{R}^{n \times k}} \; \frac{1}{2} \sum_{i, j = 1}^n W_{ij} \|Y_i - Y_j\|_2^2 = \operatorname{tr}(Y^{\mathsf T} L Y) \qquad \text{subject to} \qquad Y^{\mathsf T} D Y = I_k, \quad Y^{\mathsf T} D \mathbf{1} = 0.$$

Then the minimum value is $\sum_{r=1}^k \lambda_r$, attained precisely when the columns of $Y$ form a $D$-orthonormal basis of the span of $k$ generalized eigenvectors corresponding to $\lambda_1, \dots, \lambda_k$. Under the substitution $Z = D^{1/2} Y$, this reduces directly to the Rayleigh–Ritz minimization problem for $L_{\mathrm{sym}}$, mirroring [Hall's spectral drawing theorem](../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/sum-eigenvalues-le-sum-quadratic-form.md) (which uses $Y^{\mathsf T} Y = I_k$ without the degree matrix $D$).

## Depends on

- [Weighted Laplacian of a multigraph](../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/laplacian.md)
- [Hall's spectral drawing is optimal](../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/sum-eigenvalues-le-sum-quadratic-form.md)
- [Unnormalized, random-walk, and symmetric normalized geometric graph Laplacians](geometric-graph-laplacians.md)

## Proof depends on

- [The Laplacian of nonnegative weights is positive semidefinite](../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/pos-semidef-laplacian.md)
- [Hall's spectral drawing is optimal](../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/sum-eigenvalues-le-sum-quadratic-form.md)
- [Normalized](../../../../GraphTheory/algebraic-graph-theory/graph-spectra/laplacian-scores-of-weighted-graph-signals/normalized.md)

## Sources

- M. Belkin and P. Niyogi, [Laplacian eigenmaps for dimensionality reduction and data representation](https://doi.org/10.1162/089976603321780317), *Neural Computation* 15 (2003), 1373–1396, §2–§3 (pp. 1376–1380).
