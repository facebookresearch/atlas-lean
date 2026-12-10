# Convexity and differentiability of thermodynamic pressure

For a stable, tempered classical system, $(\beta, \alpha) \mapsto \beta p(\beta, \alpha/\beta)$ is jointly convex and continuous on $(0,\infty) \times \mathbb{R}$, and for each fixed $\beta$ it is differentiable in $\mu$ off an at most countable set.

Let $\Phi : \mathbb{R}^d \to (-\infty, +\infty]$ be a stable, tempered even pair potential, and let $p(\beta, \mu)$ be the infinite-volume grand-canonical pressure from Ruelle's theorem. Parameterize the grand-canonical weight by $(\beta, \alpha) \in (0, \infty) \times \mathbb{R}$ with $\alpha = \beta \mu$ (so $z = e^\alpha$), and define the dimensionless pressure $\psi(\beta, \alpha) = \beta p(\beta, \alpha / \beta)$.

**Theorem.**

1. (Joint convexity and continuity.) For every bounded measurable $\Lambda$ with $|\Lambda| > 0$, the finite-volume map $(\beta, \alpha) \mapsto |\Lambda|^{-1} \log \Xi_\Lambda$ is jointly convex on $(0, \infty) \times \mathbb{R}$ (by Hölder's inequality). Consequently, its pointwise limit $\psi(\beta, \alpha)$ is finite, jointly convex, and continuous on $(0, \infty) \times \mathbb{R}$.

2. (Monotonicity and one-sided derivatives.) For fixed $\beta > 0$, $\mu \mapsto p(\beta, \mu)$ is convex, nondecreasing, and locally Lipschitz on $\mathbb{R}$. Its left and right derivatives $\rho_-(\beta,\mu) = \partial_\mu^- p(\beta,\mu)$ and $\rho_+(\beta,\mu) = \partial_\mu^+ p(\beta,\mu)$ exist everywhere, satisfy $0 \le \rho_- \le \rho_+$, and agree for all $\mu$ outside an at most countable set.

3. (Thermodynamic identity.) Whenever $\mu \mapsto p(\beta, \mu)$ is differentiable at $\mu$, the finite-volume grand-canonical particle density $|\Lambda_n|^{-1} \langle N \rangle_{\Lambda_n}$ converges along every Van Hove sequence to $\partial_\mu p(\beta, \mu)$, and the isothermal compressibility $\kappa_T = \rho^{-2} \partial_\mu \rho \ge 0$ whenever $\rho > 0$ and the second derivative exists.

## Depends on

- [Ruelle's theorem on existence of thermodynamic pressure](ruelle-existence-of-thermodynamic-pressure.md): existence and finiteness of the thermodynamic pressure $p(\beta, \mu)$
- [Continuum grand-canonical partition function and grand potential](../ensembles-and-equivalence/grand-canonical-ensemble-and-grand-potential.md): finite-volume grand-canonical partition function $\Xi_\Lambda$

## Proof depends on

- [Ruelle's theorem on existence of thermodynamic pressure](ruelle-existence-of-thermodynamic-pressure.md): pointwise convergence of finite-volume pressures to $p(\beta,\mu)$
- [Continuum grand-canonical partition function and grand potential](../ensembles-and-equivalence/grand-canonical-ensemble-and-grand-potential.md): finite-volume grand-canonical partition function $\Xi_\Lambda$ (Hölder convexity)

## Sources

- D. Ruelle, *Statistical Mechanics: Rigorous Results*, W. A. Benjamin, 1969, Chapter 3, §3.4, [doi:10.1142/4090](https://doi.org/10.1142/4090).
- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Theorem 3.22 and Appendix B.2 (Griffiths' lemma), [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
