# Min–max formulas for the graph and manifold energies

For the unnormalized Dirichlet forms on a sampled manifold, the eigenvalues with index $1\le k\le n$ satisfy

$$
\lambda_k^h=\min_{\substack{E\subset L^2(\mu_n)\\\dim E=k}}\max_{0\ne u\in E}\frac{b_h(u)}{\|u\|_n^2},\qquad
\lambda_k=\min_{\substack{F\subset H^1(M)\\\dim F=k}}\max_{0\ne f\in F}\frac{D(f)}{\|f\|^2}.
$$

Both minima range over linear subspaces. The continuum formula holds for all $k\ge1$.

## Depends on

- [Dirichlet forms for the unnormalized graph on a sampled manifold](dirichlet-forms-for-sampled-manifolds.md)

## Proof depends on

- [Courant–Fischer min–max, extremal subspace form](../../../../../Analysis/operator-theory/eigenvalue-inequalities/courant-fischer-min-max-theorem/exists-tail-submodule.md)
- [Courant–Fischer min–max, lower-bound form](../../../../../Analysis/operator-theory/eigenvalue-inequalities/courant-fischer-min-max-theorem/exists-unit-ge-of-submodule.md)
- [Eigenvalues and min–max for a closed form with compactly embedded domain](../../../../../Analysis/operator-theory/spectral-theory/partial-hilbert-operators/quadratic-forms-and-friedrichs-extension/min-max-for-a-form-with-compactly-embedded-domain.md), for the continuum formula
- [The domain of the weighted Dirichlet energy on a closed manifold is compactly embedded](compactly-embedded-domain-of-the-weighted-energy.md), for its hypotheses

## Expansion

The two steps for the manifold have pages, listed above: the compact resolvent and the variational principle for a closed form with compactly embedded domain, and the hypotheses of this principle for the weighted energy. The graph side is the finite-dimensional Courant–Fischer theorem. It remains to settle these two pages, and to compare the statement with (1.29)–(1.30) of the article cited below.

## Sources

- N. García Trillos, M. Gerlach, M. Hein and D. Slepčev, [*Error estimates for spectral convergence of the graph Laplacian on random geometric graphs toward the Laplace–Beltrami operator*](https://doi.org/10.1007/s10208-019-09436-w), Found. Comput. Math. 20 (2020), 827–887, [arXiv:1801.10108v1](https://arxiv.org/pdf/1801.10108v1#page=16), §1.4, (1.29)–(1.30), pp. 16–17, with unit weights.
