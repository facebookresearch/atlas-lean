# A locally unbiased single-copy estimator attains the quantum Cramér–Rao bound

When $F_Q(\rho_{\theta_0}) > 0$, the estimator $\hat{\theta}(j) = \theta_0 + \ell_j / F_Q(\rho_{\theta_0})$ on the SLD-eigenbasis outcome $j$ is locally unbiased at $\theta_0$ with variance $1/F_Q(\rho_{\theta_0})$.

Let $\rho_\theta$ ($\theta \in I \subseteq \mathbb{R}$) be a $C^1$ family of density operators on a positive finite-dimensional Hilbert space $\mathcal{H}$ with SLD $L_{\theta_0}$ at an interior point $\theta_0 \in I$. Since $L_{\theta_0}$ is Hermitian, it admits an orthonormal eigenbasis $\{|e_j\rangle\}_{j=1}^{d}$ with real eigenvalues $\ell_j \in \mathbb{R}$, $L_{\theta_0} = \sum_{j=1}^{d} \ell_j |e_j\rangle\langle e_j|$, defining the projective measurement $P_j = |e_j\rangle\langle e_j|$.

**Theorem.** Whenever $F_Q(\rho_{\theta_0}) > 0$, the single-copy estimator $\hat{\theta}(j) = \theta_0 + \ell_j / F_Q(\rho_{\theta_0})$ on the outcome $j$ of $\{P_j\}$ is locally unbiased at $\theta_0$ ($\mathbb{E}_{\theta_0}[\hat{\theta}] = \theta_0$ and $\partial_\theta \mathbb{E}_\theta[\hat{\theta}]|_{\theta_0} = 1$) with exact variance $\operatorname{Var}_{\theta_0}(\hat{\theta}) = 1 / F_Q(\rho_{\theta_0})$.

## Proof sketch

With $p_\theta(j) = \operatorname{Tr}(P_j \rho_\theta)$, $\sum_j \ell_j p_{\theta_0}(j) = \operatorname{Tr}(\rho_{\theta_0} L_{\theta_0}) = 0$, $\sum_j \ell_j \partial_\theta p_{\theta_0}(j) = \operatorname{Tr}(\partial_\theta \rho_{\theta_0} L_{\theta_0}) = F_Q(\rho_{\theta_0})$ and $\sum_j \ell_j^2 p_{\theta_0}(j) = F_Q(\rho_{\theta_0})$, which give the mean, its derivative and the variance.

## Depends on

- [Attainability of the single-parameter quantum Cramér–Rao bound via SLD eigenbasis](attainability-of-single-parameter-quantum-cramer-rao-bound.md)

## Proof depends on

- [Attainability of the single-parameter quantum Cramér–Rao bound via SLD eigenbasis](attainability-of-single-parameter-quantum-cramer-rao-bound.md)

## Sources

- S. L. Braunstein and C. M. Caves, *Statistical distance and the geometry of quantum states*, Phys. Rev. Lett. 72 (1994), 3439–3443, equations (12)–(14). <https://doi.org/10.1103/PhysRevLett.72.3439>
