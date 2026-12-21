# Graph-neural-network over-squashing via negative discrete Ricci curvature

In a message-passing graph neural network (MPNN) with differentiable updates satisfying the derivative bounds below, Jacobian sensitivity between vertices at distance $r$ is bounded by powers of the augmented normalized adjacency matrix, and edges with strongly negative balanced Forman curvature force $O(\delta^{1/4})$ mean sensitivity on the specified subset of their $2$-hop neighborhoods under the stated conditions on $\delta$.

Let $G = (V, E)$ be a finite simple connected graph with adjacency matrix $A$, self-loop adjacency $\tilde{A} = A + I$, degree matrix $\tilde{D} = D + I$, and normalized propagation matrix $\hat{A} = \tilde{D}^{-1/2} \tilde{A} \tilde{D}^{-1/2}$. Consider an $L$-layer message-passing graph neural network ($L \ge 2$) updating vector vertex features $h_i^{(\ell)} \in \mathbb{R}^p$ via

$$h_i^{(\ell+1)} = \phi_\ell\!\left(h_i^{(\ell)},\; \sum_{j \in V} \hat{A}_{ij}\, \psi_\ell\bigl(h_i^{(\ell)}, h_j^{(\ell)}\bigr)\right),$$

with positive derivative operator-norm bounds $\|\nabla \phi_\ell\| \le \alpha_{\mathrm{mp}}$ and $\|\nabla \psi_\ell\| \le \beta_{\mathrm{mp}}$ ($\alpha_{\mathrm{mp}}, \beta_{\mathrm{mp}} > 0$) for all $0 \le \ell \le L - 1$.

**Jacobian sensitivity bound.** For every pair of vertices $i, k \in V$ at graph distance $r = d_G(i, k)$ with $1 \le r \le L$, the Jacobian of the $r$-layer representation at $k$ with respect to the initial feature $x_i = h_i^{(0)}$ satisfies

$$\left\|\frac{\partial h_k^{(r)}}{\partial x_i}\right\| \le (\alpha_{\mathrm{mp}} \beta_{\mathrm{mp}})^r\, \bigl(\hat{A}^r\bigr)_{ki}.$$

**Curvature-induced bottleneck (over-squashing).** Let $i \sim j$ be an edge with $d_i \le d_j$ and suppose there exists $\delta > 0$ such that $\delta < (\max\{d_i, d_j\})^{-1/2}$, $\delta < \gamma_{\max}(i, j)^{-1}$ (when $\gamma_{\max}(i, j) > 0$), and [balanced Forman curvature](balanced-forman-curvature.md) satisfies $\mathrm{Ric}(i, j) \le -2 + \delta$. Then there exists a subset $Q_j \subset S_2(i)$ of vertices at distance $2$ from $i$ with $|Q_j| > \delta^{-1}$ such that for every $0 \le \ell_0 \le L - 2$,

$$\frac{1}{|Q_j|} \sum_{k \in Q_j} \left\|\frac{\partial h_k^{(\ell_0 + 2)}}{\partial h_i^{(\ell_0)}}\right\| < (\alpha_{\mathrm{mp}} \beta_{\mathrm{mp}})^2\, \delta^{1/4},$$

demonstrating that negatively curved edges act as information bottlenecks where $2$-hop message sensitivity collapses as $\mathrm{Ric}(i, j) \to -2$.

## Depends on

- [Alpha-lazy Ollivier–Ricci curvature of a graph](ollivier-ricci-curvature.md)
- [Balanced Forman curvature of a graph edge](balanced-forman-curvature.md)
- [Normalized](../../../../GraphTheory/algebraic-graph-theory/graph-spectra/laplacian-scores-of-weighted-graph-signals/normalized.md)

## Proof depends on

- [Balanced Forman curvature of a graph edge](balanced-forman-curvature.md)
- [Lin–Lu–Yau limit Ricci curvature of a graph](lin-lu-yau-limit-ricci-curvature.md)

## Expansion

To break this frontier geometric-deep-learning result into formalizable leaves:

1. Formal definition of an $L$-layer message-passing neural network (MPNN) over a finite graph with positive derivative-norm bounds $\alpha_{\mathrm{mp}}, \beta_{\mathrm{mp}} > 0$, and inductive chain-rule proof of the Jacobian bound $\|\partial h_k^{(r)} / \partial x_i\| \le (\alpha_{\mathrm{mp}} \beta_{\mathrm{mp}})^r (\hat{A}^r)_{ki}$ for $1 \le r \le L$ (Topping et al. 2022, Lemma 1).
2. Local $2$-hop path-count and degree bound for an edge satisfying $d_i \le d_j$, $\delta < (\max\{d_i, d_j\})^{-1/2}$, $\delta < \gamma_{\max}^{-1}$, and $\mathrm{Ric}(i, j) \le -2 + \delta$, bounding the mean entry of $(\hat{A}^2)_{ki}$ over $Q_j \subset S_2(i)$ with $|Q_j| > \delta^{-1}$ (Topping et al. 2022, Theorem 4).
3. Analysis of curvature-based graph rewiring (Stochastic Discrete Ricci Flow; Topping et al. 2022, §4, Algorithm 1), studying how adding candidate edges around negatively curved edges changes $\mathrm{Ric}(i, j)$ (including cases where increased $4$-cycle degeneracy $\gamma_{\max}$ lowers the square term) and affects the $(\hat{A}^2)_{ki}$ sensitivity bound.

## Sources

- J. Topping, F. Di Giovanni, B. P. Chamberlain, X. Dong, and M. M. Bronstein, [Understanding over-squashing and bottlenecks on graphs via curvature](https://openreview.net/forum?id=7UmjRGzp-A), *International Conference on Learning Representations (ICLR 2022)*, 2022, Lemma 1, Theorem 4, and §4 (Algorithm 1).
