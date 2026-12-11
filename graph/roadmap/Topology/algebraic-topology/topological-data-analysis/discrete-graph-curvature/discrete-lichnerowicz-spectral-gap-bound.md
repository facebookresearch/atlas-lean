# Discrete Lichnerowicz spectral-gap theorem for graph curvature

A uniform positive lower bound $k_0 > 0$ on the Ollivier–Ricci or Lin–Lu–Yau curvature of every edge of a finite connected graph implies a spectral-gap lower bound $\lambda_1 \ge k_0$ for the corresponding random-walk graph Laplacian.

Let $G = (V, E)$ be a finite connected simple graph with $|V| \ge 2$, let $P_\alpha$ be the transition matrix of the $\alpha$-lazy simple random walk ($\alpha \in [0, 1)$), and let $\Delta_{\mathrm{rw}} = I - P_0$ be the [random-walk graph Laplacian](../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/random-walk.md) with real eigenvalues $0 = \lambda_0 < \lambda_1(\Delta_{\mathrm{rw}}) \le \dots \le \lambda_{|V|-1}(\Delta_{\mathrm{rw}}) \le 2$.

1. *Fixed idleness $\alpha \in [0, 1)$:* If $\kappa_\alpha(u, v) \ge k_0 > 0$ for every edge $\{u, v\} \in E$, then the smallest positive eigenvalue of $I - P_\alpha = (1 - \alpha)\Delta_{\mathrm{rw}}$ satisfies

$$\lambda_1(I - P_\alpha) \ge k_0, \qquad \text{and hence} \qquad \lambda_1(\Delta_{\mathrm{rw}}) \ge \frac{k_0}{1 - \alpha}.$$

2. *Lin–Lu–Yau limit form:* If $\kappa_{\mathrm{LLY}}(u, v) \ge k_0 > 0$ for every edge $\{u, v\} \in E$, then

$$\lambda_1(\Delta_{\mathrm{rw}}) \ge k_0.$$

Consequently, by the [easy direction of Cheeger's inequality for conductance](../../../../GraphTheory/algebraic-graph-theory/part-02/conductance-and-cheeger-s-inequality/mul-volume-mul-volume-compl-le-of-forall.md), positive Lin–Lu–Yau Ricci curvature yields the conductance bound $h(G) \ge k_0 / 2$ (and Topping et al. 2022, Proposition 5 obtain the analogous bound under a positive lower bound on balanced Forman curvature), whereas conversely [sparse expanders cannot have non-negative curvature](../../../../GraphTheory/graph-families-and-operations/expander-graphs/nonnegatively-curved-expanders-exist-ref.md). Both $K_n$ and $C_4$ attain exact equality $\lambda_1(\Delta_{\mathrm{rw}}) = \kappa_{\mathrm{LLY}}$.

## Depends on

- [Ollivier–Ricci coarse curvature of a Markov chain and graph](ollivier-ricci-curvature.md)
- [Lin–Lu–Yau limit Ricci curvature of a graph](lin-lu-yau-limit-ricci-curvature.md)
- [Random Walk](../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/random-walk.md)
- [Algebraic connectivity](../../../../GraphTheory/algebraic-graph-theory/part-01/graph-laplacians-and-cheeger-s-inequality/algebraic-connectivity.md)

## Proof depends on

- [Ollivier–Ricci coarse curvature of a Markov chain and graph](ollivier-ricci-curvature.md)
- [Kantorovich duality and universal bounds for Ollivier–Ricci graph curvature](ollivier-ricci-kantorovich-duality-and-bounds.md)
- [Lin–Lu–Yau limit Ricci curvature of a graph](lin-lu-yau-limit-ricci-curvature.md)
- [Easy direction of Cheeger's inequality for conductance](../../../../GraphTheory/algebraic-graph-theory/part-02/conductance-and-cheeger-s-inequality/mul-volume-mul-volume-compl-le-of-forall.md)

## Sources

- Y. Ollivier, [Ricci curvature of Markov chains on metric spaces](https://doi.org/10.1016/j.jfa.2008.11.001), *Journal of Functional Analysis* 256 (2009), 810–864, Proposition 30 (p. 835).
- Y. Lin, L. Lu, and S.-T. Yau, [Ricci curvature of graphs](https://doi.org/10.2748/tmj/1325886283), *Tohoku Mathematical Journal* 63 (2011), 605–627, Theorem 4.2 (p. 618).
- J. Topping, F. Di Giovanni, B. P. Chamberlain, X. Dong, and M. M. Bronstein, [Understanding over-squashing and bottlenecks on graphs via curvature](https://openreview.net/forum?id=7UmjRGzp-A), *International Conference on Learning Representations (ICLR 2022)*, 2022, Proposition 5.
