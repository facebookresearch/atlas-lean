# Limit-free graph-Laplacian characterization of Lin–Lu–Yau curvature

The Lin–Lu–Yau Ricci curvature between any two distinct vertices $x$ and $y$ equals the infimum of $(\Delta_{\mathrm{rw}} f(y) - \Delta_{\mathrm{rw}} f(x)) / d_G(x, y)$ over all $1$-Lipschitz functions attaining $f(y) - f(x) = d_G(x, y)$, providing a limit-free dual formula directly in terms of the graph Laplacian.

Let $G = (V, E)$ be a locally finite simple connected graph without isolated vertices, let $d_G$ be the shortest-path metric, and let $\Delta_{\mathrm{rw}}$ be the positive semidefinite [random-walk graph Laplacian](../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/random-walk.md):

$$(\Delta_{\mathrm{rw}} f)(x) = f(x) - \frac{1}{\deg(x)} \sum_{z \sim x} f(z).$$

(In the opposite sign convention $\Delta = -\Delta_{\mathrm{rw}}$ used in Münch–Wojciechowski 2019, $\Delta_{\mathrm{rw}} f(y) - \Delta_{\mathrm{rw}} f(x) = \Delta f(x) - \Delta f(y)$.) For every pair of distinct vertices $x, y \in V$, the [Lin–Lu–Yau Ricci curvature](lin-lu-yau-limit-ricci-curvature.md) satisfies

$$\kappa_{\mathrm{LLY}}(x, y) = \inf_{\substack{f \in \mathrm{Lip}(1) \\ f(y) - f(x) = d_G(x, y)}} \frac{\Delta_{\mathrm{rw}} f(y) - \Delta_{\mathrm{rw}} f(x)}{d_G(x, y)},$$

where $\mathrm{Lip}(1) = \{f \colon V \to \mathbb{R} : |f(u) - f(v)| \le d_G(u, v) \text{ for all } u, v \in V\}$. Because this variational expression avoids the limit $\alpha \to 1^-$, it extends Ollivier–Ricci curvature cleanly to arbitrary weighted graph Laplacians and yields a discrete Laplacian comparison principle.

## Depends on

- [Lin–Lu–Yau limit Ricci curvature of a graph](lin-lu-yau-limit-ricci-curvature.md)
- [Random Walk](../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/random-walk.md)
- [Kantorovich duality and universal bounds for Ollivier–Ricci graph curvature](ollivier-ricci-kantorovich-duality-and-bounds.md)

## Proof depends on

- [Lin–Lu–Yau limit Ricci curvature of a graph](lin-lu-yau-limit-ricci-curvature.md)
- [Kantorovich duality and universal bounds for Ollivier–Ricci graph curvature](ollivier-ricci-kantorovich-duality-and-bounds.md)

## Sources

- F. Münch and R. K. Wojciechowski, [Ollivier Ricci curvature for general graph Laplacians: heat equation, Laplacian comparison, non-explosion and diameter bounds](https://doi.org/10.1016/j.aim.2019.106759), *Advances in Mathematics* 356 (2019), 106759, Theorem 2.1.
