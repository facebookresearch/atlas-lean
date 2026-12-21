# Discrete Lichnerowicz spectral-gap theorem for graph curvature

A uniform positive lower bound $k_0 > 0$ on the Ollivier–Ricci or Lin–Lu–Yau curvature of every edge of a finite connected graph with at least two vertices implies a spectral-gap lower bound $\lambda_1 \ge k_0$ for the corresponding random-walk graph Laplacian.

Let $G = (V, E)$ be a finite connected simple graph with $|V| \ge 2$, let $P_\alpha$ be the transition matrix of the $\alpha$-lazy simple random walk ($\alpha \in [0, 1)$), and let $\Delta_{\mathrm{rw}} = I - P_0$ be the [random-walk graph Laplacian](../../../../GraphTheory/algebraic-graph-theory/graph-spectra/laplacian-scores-of-weighted-graph-signals/random-walk.md) with real eigenvalues $0 = \lambda_0 < \lambda_1(\Delta_{\mathrm{rw}}) \le \dots \le \lambda_{|V|-1}(\Delta_{\mathrm{rw}}) \le 2$.

**Fixed idleness $\alpha \in [0, 1)$.** If $\kappa_\alpha(u, v) \ge k_0 > 0$ for every edge $\{u, v\} \in E$ (extending to all distinct vertex pairs by locality on $1$-geodesic graphs, Ollivier 2009, Proposition 19), then the smallest positive eigenvalue of $I - P_\alpha = (1 - \alpha)\Delta_{\mathrm{rw}}$ satisfies

$$\lambda_1(I - P_\alpha) \ge k_0, \qquad \text{and hence} \qquad \lambda_1(\Delta_{\mathrm{rw}}) \ge \frac{k_0}{1 - \alpha}.$$

**Lin–Lu–Yau limit form.** If $\kappa_{\mathrm{LLY}}(u, v) \ge k_0 > 0$ for every edge $\{u, v\} \in E$, then

$$\lambda_1(\Delta_{\mathrm{rw}}) \ge k_0.$$

## Depends on

- [Alpha-lazy Ollivier–Ricci curvature of a graph](ollivier-ricci-curvature.md)
- [Positive Ollivier–Ricci curvature implies spectral gap and ergodicity](../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/wasserstein-curvature-and-mcmc-couplings/ollivier-ricci-spectral-gap-and-uniqueness.md)
- [Lin–Lu–Yau limit Ricci curvature of a graph](lin-lu-yau-limit-ricci-curvature.md)
- [Random Walk](../../../../GraphTheory/algebraic-graph-theory/graph-spectra/laplacian-scores-of-weighted-graph-signals/random-walk.md)

## Proof depends on

- [Alpha-lazy Ollivier–Ricci curvature of a graph](ollivier-ricci-curvature.md)
- [Positive Ollivier–Ricci curvature implies spectral gap and ergodicity](../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/wasserstein-curvature-and-mcmc-couplings/ollivier-ricci-spectral-gap-and-uniqueness.md)
- [Kantorovich duality and universal bounds for Ollivier–Ricci graph curvature](ollivier-ricci-kantorovich-duality-and-bounds.md)
- [Lin–Lu–Yau limit Ricci curvature of a graph](lin-lu-yau-limit-ricci-curvature.md)

## Sources

- Y. Ollivier, [Ricci curvature of Markov chains on metric spaces](https://doi.org/10.1016/j.jfa.2008.11.001), *Journal of Functional Analysis* 256 (2009), 810–864, Proposition 19 and Proposition 30 (Corollary 30 in arXiv:math/0701886v4).
- Y. Lin, L. Lu, and S.-T. Yau, [Ricci curvature of graphs](https://doi.org/10.2748/tmj/1325886283), *Tohoku Mathematical Journal* 63 (2011), 605–627, Theorem 4.2 (p. 618).
