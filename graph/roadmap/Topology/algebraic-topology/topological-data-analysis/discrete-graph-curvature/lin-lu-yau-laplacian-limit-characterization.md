# Limit-free graph-Laplacian characterization of Lin–Lu–Yau curvature

The Lin–Lu–Yau Ricci curvature between any two distinct vertices $x$ and $y$ equals the infimum of $(\Delta_{\mathrm{rw}} f(y) - \Delta_{\mathrm{rw}} f(x)) / d_G(x, y)$ over finitely supported $1$-Lipschitz functions attaining $f(y) - f(x) = d_G(x, y)$.

Let $G = (V, E)$ be a locally finite simple connected graph without isolated vertices, let $d_G$ be the shortest-path metric, and let $\Delta_{\mathrm{rw}}$ be the [random-walk graph Laplacian](../../../../GraphTheory/algebraic-graph-theory/graph-spectra/laplacian-scores-of-weighted-graph-signals/random-walk.md), positive semidefinite in the degree-weighted inner product $\langle f, g \rangle = \sum_x \deg(x) f(x) g(x)$:

$$(\Delta_{\mathrm{rw}} f)(x) = f(x) - \frac{1}{\deg(x)} \sum_{z \sim x} f(z).$$

(In the opposite sign convention $\Delta = -\Delta_{\mathrm{rw}}$ used in Münch–Wojciechowski 2019, $\Delta_{\mathrm{rw}} f(y) - \Delta_{\mathrm{rw}} f(x) = \Delta f(x) - \Delta f(y)$.) For every pair of distinct vertices $x, y \in V$, the [Lin–Lu–Yau Ricci curvature](lin-lu-yau-limit-ricci-curvature.md) satisfies

$$\kappa_{\mathrm{LLY}}(x, y) = \inf_{\substack{f \in \mathrm{Lip}_0(1) \\ f(y) - f(x) = d_G(x, y)}} \frac{\Delta_{\mathrm{rw}} f(y) - \Delta_{\mathrm{rw}} f(x)}{d_G(x, y)},$$

where $\mathrm{Lip}_0(1)$ denotes finitely supported $1$-Lipschitz functions on $(V, d_G)$ (and on a locally finite graph this equals the infimum over all $1$-Lipschitz functions because $\Delta_{\mathrm{rw}} f(x)$ and $\Delta_{\mathrm{rw}} f(y)$ depend only on $1$-balls around $x$ and $y$). Because this variational expression avoids the limit $\alpha \to 1^-$, Münch–Wojciechowski (2019, §2 and Theorem 4.1) use it to extend Ollivier–Ricci curvature to general weighted graph Laplacians and establish a discrete Laplacian comparison theorem.

## Depends on

- [Lin–Lu–Yau limit Ricci curvature of a graph](lin-lu-yau-limit-ricci-curvature.md)
- [Random Walk](../../../../GraphTheory/algebraic-graph-theory/graph-spectra/laplacian-scores-of-weighted-graph-signals/random-walk.md)
- [Kantorovich duality and universal bounds for Ollivier–Ricci graph curvature](ollivier-ricci-kantorovich-duality-and-bounds.md)

## Proof depends on

- [Lin–Lu–Yau limit Ricci curvature of a graph](lin-lu-yau-limit-ricci-curvature.md)
- [Kantorovich duality and universal bounds for Ollivier–Ricci graph curvature](ollivier-ricci-kantorovich-duality-and-bounds.md)

## Sources

- F. Münch and R. K. Wojciechowski, [Ollivier Ricci curvature for general graph Laplacians: heat equation, Laplacian comparison, non-explosion and diameter bounds](https://doi.org/10.1016/j.aim.2019.106759), *Advances in Mathematics* 356 (2019), 106759, §2, Theorem 2.1, and Theorem 4.1.
