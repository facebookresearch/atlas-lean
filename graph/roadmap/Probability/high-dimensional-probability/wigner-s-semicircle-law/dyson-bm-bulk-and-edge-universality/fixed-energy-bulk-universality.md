# Fixed-energy bulk universality

Fix a symmetry class $\beta\in\{1,2\}$. For each $N\ge 2$, let $H_N$ be an $N\times N$ real symmetric ($\beta=1$) or complex Hermitian ($\beta=2$) generalized Wigner matrix, and let $\mu_N$ be the probability law of its ordered eigenvalues $u_1\le\cdots\le u_N$ on the ordered simplex. Let $\widetilde\mu_N$ be the symmetrization of $\mu_N$ over all $N!$ permutations. The $k$-point eigenvalue correlation function $p_N^{(k)}$ is the $k$-coordinate marginal

$$
p_N^{(k)}(du_1\cdots du_k)
:=\int_{\mathbb{R}^{N-k}}\widetilde\mu_N(du_1\cdots du_N).
$$

When $\widetilde\mu_N$ has a density, this is equation (2.2); otherwise $p_N^{(k)}$ is read as a measure, distributionally after integration against a regular test function, as in footnote 1 of the source. Write

$$
\rho_{\mathrm{sc}}(E)=\frac{1}{2\pi}\sqrt{(4-E^2)_+}
$$

for the semicircle density.

For the GOE ($\beta=1$) or GUE ($\beta=2$), let $p_{N,\beta}^{(k)}$ be its $k$-point eigenvalue correlation function and define $\rho_{k,\beta}$ as the microscopic bulk limit

$$
\rho_{k,\beta}(\boldsymbol v)
:=\lim_{N\to\infty}\frac{p_{N,\beta}^{(k)}\!\left(E+\frac{v_1}{N\rho_{\mathrm{sc}}(E)},\ldots,E+\frac{v_k}{N\rho_{\mathrm{sc}}(E)}\right)}{\rho_{\mathrm{sc}}(E)^k}.
$$

Equation (2.3) and the following paragraph of the source give the existence of this limit and its independence of $E\in(-2,2)$ in both symmetry classes. The sequence $(H_N)_{N\ge2}$ has **fixed-energy bulk universality** if, for every integer $k\ge1$, every $\kappa\in(0,2)$, and every continuous compactly supported $O:\mathbb R^k\to\mathbb R$, uniformly for $E\in[-2+\kappa,2-\kappa]$,

$$
\lim_{N\to\infty}\int_{\mathbb R^k}O(\boldsymbol\alpha)\left[\frac{p_N^{(k)}\!\left(E+\frac{\alpha_1}{N\rho_{\mathrm{sc}}(E)},\ldots,E+\frac{\alpha_k}{N\rho_{\mathrm{sc}}(E)}\right)}{\rho_{\mathrm{sc}}(E)^k}-\rho_{k,\beta}(\boldsymbol\alpha)\right]d\boldsymbol\alpha=0.
$$

When an eigenvalue law has no density, its correlation function is understood as a correlation measure and the displayed expression is its integral against $O$.

## Depends on

- [Semicircle density](../semicircle-pdfreal.md)
- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md)

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, *Comm. Pure Appl. Math.* 69 (2016), no. 10, 1815–1881, [DOI](https://doi.org/10.1002/cpa.21624), Section 2.1, equations (2.2)–(2.4). Read in the [authors' manuscript](https://cims.nyu.edu/~bourgade/papers/WignerDysonMehta.pdf) (2015-09-14, the later version than arXiv v3), whose numbering these locators follow; the published numbering and text were not checked.
