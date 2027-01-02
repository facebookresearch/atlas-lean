# Spectral rates on sampled manifolds

- [Dirichlet forms for the unnormalized graph on a sampled manifold](dirichlet-forms-for-sampled-manifolds.md)
- [Transport cells, discretization and kernel interpolation](transport-cells-and-kernel-interpolation.md)
- [Uniform transport to an independent sample on a manifold](uniform-transport-to-a-manifold-sample.md)
- [Norm and Dirichlet energy of cell averages](dirichlet-energy-of-cell-averages.md)
- [Norm and Dirichlet energy of the kernel interpolant](dirichlet-energy-of-kernel-interpolation.md)
- [The domain of the weighted Dirichlet energy on a closed manifold is compactly embedded](compactly-embedded-domain-of-the-weighted-energy.md)
- [Min–max formulas for the graph and manifold energies](min-max-for-sampled-manifold-energies.md)
- [Relative eigenvalue error for the unnormalized graph on a sampled manifold](relative-eigenvalue-error-for-a-sampled-manifold.md)
- [Almost sure eigenvalue rate at the transport bandwidth](almost-sure-eigenvalue-rate-for-a-manifold-sample.md)
- [Comparison parameters for the unnormalized epsilon graph](epsilon-graph-comparison-parameters.md)
- [Transport from an auxiliary sampling density](transport-from-an-auxiliary-sampling-density.md)
- [Variational eigenvalue bound with an auxiliary density](variational-eigenvalue-bound-with-an-auxiliary-density.md)
- [Bias of the ambient epsilon kernel at a manifold point](bias-of-the-ambient-epsilon-kernel-at-a-manifold-point.md)
- [Uniform sample-point consistency via conditional Bernstein bounds](uniform-sample-point-consistency-via-conditional-bernstein-bounds.md)
- [Empirical eigenvector rates for epsilon graphs](empirical-eigenvector-rates-for-epsilon-graphs.md)
- [Linear eigenvalue rate for epsilon graphs](linear-eigenvalue-rate-for-epsilon-graphs.md)
- [Two-regime eigenvalue bounds for neighborhood graph denoising](two-regime-weyl-bound-for-neighborhood-graphs.md)
- [Bi-Lipschitz cell grids on Lipschitz domains and closed manifolds](bi-lipschitz-cell-grids-on-domains-and-manifolds.md)
- [Every cell of a grid contains its expected number of sample points up to a constant factor](sample-counts-in-the-cells-of-a-grid.md)
- [Poincaré inequality for a weighted graph blown up from a box](poincare-inequality-for-a-graph-blown-up-from-a-box.md)
- [Lower bound for all nonzero eigenvalues of a neighborhood graph](lower-eigenvalue-bound-for-neighborhood-graphs.md)
- [Upper bound for all eigenvalues of a neighborhood graph](upper-eigenvalue-bound-for-neighborhood-graphs.md)

## Comparing the rates

For the transport estimate, the graph operator includes the factor $2/\sigma$ relative to the unnormalized geometric Laplacian. The transport bandwidth is $((\log n)^{q_m}n^{-1/m})^{1/2}$ with $q_2=3/4$ and $q_m=1/m$ for $m\ge3$. The eigenvector in Theorem 5 of the first author version is interpolated before comparison in $L^2(\mu)$. That version displays the same bandwidth order for the interpolant as for the eigenvalues; Calder and García Trillos describe the earlier eigenvector rate with a square-root loss. The empirical eigenvector page uses their own two estimates instead.

For the latter paper the graph operator is the unnormalized geometric Laplacian without that factor. The continuum comparison is with $\sigma\Delta_p$. For $\varepsilon=B(\log n/n)^{1/(m+4)}$ with $B$ sufficiently large, both the eigenvalue error and the empirical eigenvector error are of order at most $\varepsilon$ with high probability. The exponent improves the earlier eigenvalue exponent for $m\ge5$. Comparing an eigenfunction at the sample points differs from comparing its measure–function pair in the $TL^2$ metric.

- N. García Trillos, M. Gerlach, M. Hein and D. Slepčev, [*Error estimates for spectral convergence of the graph Laplacian on random geometric graphs toward the Laplace–Beltrami operator*](https://doi.org/10.1007/s10208-019-09436-w), Found. Comput. Math. 20 (2020), 827–887, [arXiv:1801.10108v1](https://arxiv.org/pdf/1801.10108v1#page=10), Theorem 1, p. 10, §1.2.1, p. 8, and Theorem 5, pp. 14–15, for the interpolation convention and the rates displayed in this version.
- J. Calder and N. García Trillos, [*Improved spectral convergence rates for graph Laplacians on $\varepsilon$-graphs and $k$-NN graphs*](https://doi.org/10.1016/j.acha.2022.02.004), Appl. Comput. Harmon. Anal. 60 (2022), 123–175, [arXiv:1910.13476v2](https://arxiv.org/pdf/1910.13476v2#page=2), §1, p. 2, (1.1) and items (2)–(3); (2.4) and (2.13), pp. 5 and 7; Theorems 2.4 and 2.6, pp. 8–11; §5, pp. 37–38, for the transport metric.
