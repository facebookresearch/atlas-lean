# Coefficient characterization of Granger non-causality in stationary VAR(p) models

In a stable stationary $\mathrm{VAR}(p)$ process with nonsingular innovation covariance, component $j$ fails to linearly Granger-cause component $i$ if and only if the $(i, j)$ entry vanishes in every lag matrix $\Phi_1, \dots, \Phi_p$.

Let $d \ge 2$, $p \ge 1$, and let $(X_t)_{t \in \mathbb{Z}}$ be a stable, weakly stationary $\mathbb{R}^d$-valued reduced-form $\mathrm{VAR}(p)$ process

$$
X_t = \sum_{\ell=1}^p \Phi_\ell X_{t-\ell} + u_t,
$$

where $(u_t)_{t \in \mathbb{Z}}$ is white noise with mean $0$ and strictly positive definite covariance matrix $\Sigma_u = \operatorname{Cov}(u_t) \succ 0$ (so $u_t$ is orthogonal to $\mathcal{H}_{t-1}^V$ and the $dp \times dp$ lag covariance matrix $\Gamma_p = \operatorname{Cov}((X_{t-1}^\top, \dots, X_{t-p}^\top)^\top)$ is invertible). Let $i, j \in \{1, \dots, d\}$ be distinct coordinates.

1. **One-step Granger non-causality.** $X^{(j)}$ does not linearly Granger-cause $X^{(i)}$ relative to $V = \{1, \dots, d\}$ if and only if

$$
(\Phi_\ell)_{ij} = 0 \qquad \text{for every } \ell \in \{1, \dots, p\}.
$$

2. **Bivariate MA equivalence ($d = 2$).** When $d = 2$, $X^{(2)}$ does not linearly Granger-cause $X^{(1)}$ if and only if $(\tilde{\Psi}_k)_{12} = 0$ for every $k \ge 1$ in the causal $\mathrm{MA}(\infty)$ expansion $X_t = \sum_{k=0}^\infty \tilde{\Psi}_k u_{t-k}$. For $d \ge 3$, vanishing of $(\Phi_\ell)_{ij}$ for all $\ell \in \{1, \dots, p\}$ does not by itself force $(\tilde{\Psi}_k)_{ij} = 0$ at horizons $k \ge 2$ because indirect causal paths $j \to m \to i$ through a third variable $m \notin \{i, j\}$ can induce multi-step predictive dependence.

## Depends on

- [Stability and causal MA(∞) representation of structural VAR processes](svar-stability-and-causal-ma-representation.md)
- [Linear and distributional Granger non-causality](granger-non-causality-definition.md)

## Proof depends on

- [Stability and causal MA(∞) representation of structural VAR processes](svar-stability-and-causal-ma-representation.md)
- [Linear and distributional Granger non-causality](granger-non-causality-definition.md)
- [Population least-squares characterization](../../linear-models-multivariate/ordinary-least-squares/is-min-on-population-least-squares-iff.md)

## Sources

- H. Lütkepohl, *New Introduction to Multiple Time Series Analysis*, Springer (2005), [DOI:10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1), Chapter 2, Section 2.3.1, Corollary 2.2.1 and Proposition 2.2 (pp. 42–49).
