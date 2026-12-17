# Concavity and piecewise linearity of the Ollivier–Ricci idleness function

As a function of the idleness parameter $\alpha \in [0, 1]$, the Ollivier–Ricci edge curvature $\alpha \mapsto \kappa_\alpha(u, v)$ is concave and piecewise linear with at most three linear segments, and is strictly linear on $[\alpha_0, 1]$ for $\alpha_0 = 1/(\max(\deg(u), \deg(v)) + 1)$.

Let $G = (V, E)$ be a locally finite simple graph without isolated vertices and let $u \sim v$ be an edge with degrees $d_u = \deg(u) \ge 1$ and $d_v = \deg(v) \ge 1$. Extend [Ollivier–Ricci curvature](ollivier-ricci-curvature.md) continuously to $\alpha = 1$ by setting $\kappa_1(u, v) = 0$ (since $m_u^1 = \delta_u$, $m_v^1 = \delta_v$, and $W_1(\delta_u, \delta_v) = 1$). Then:

1. *Concavity and piecewise linearity:* The function $\alpha \mapsto \kappa_\alpha(u, v)$ is concave and piecewise linear on $[0, 1]$ with at most three linear pieces (and at most two pieces whenever $d_u = d_v$).
2. *Linearity near $\alpha = 1$:* Setting $\alpha_0 = \frac{1}{\max(d_u, d_v) + 1} \in (0, 1/2]$, the function $\alpha \mapsto \kappa_\alpha(u, v)$ is linear on $[\alpha_0, 1]$:

$$\kappa_\alpha(u, v) = \frac{1 - \alpha}{1 - \alpha_0}\, \kappa_{\alpha_0}(u, v) \qquad \text{for all } \alpha \in [\alpha_0, 1].$$

In particular, the difference quotient $h(\alpha) = \kappa_\alpha(u, v) / (1 - \alpha)$ is nondecreasing on $[0, 1)$ and constant on $[\alpha_0, 1)$, so the Lin–Lu–Yau limit as $\alpha \to 1^-$ is attained already at $\alpha = 1/2$, giving $\kappa_{\mathrm{LLY}}(u, v) = 2\kappa_{1/2}(u, v)$ for every edge of a simple graph.

## Depends on

- [Alpha-lazy Ollivier–Ricci curvature of a graph](ollivier-ricci-curvature.md)
- [Kantorovich duality and universal bounds for Ollivier–Ricci graph curvature](ollivier-ricci-kantorovich-duality-and-bounds.md)

## Proof depends on

- [Kantorovich duality and universal bounds for Ollivier–Ricci graph curvature](ollivier-ricci-kantorovich-duality-and-bounds.md)

## Sources

- D. P. Bourne, D. Cushing, S. Liu, F. Münch, and N. Peyerimhoff, [Ollivier–Ricci idleness functions of graphs](https://doi.org/10.1137/17M1134469), *SIAM Journal on Discrete Mathematics* 32(2) (2018), 1408–1424 ([arXiv:1704.04398v2](https://arxiv.org/abs/1704.04398v2)), Theorem 1.1, Theorem 4.4, and Remark 5.4 (arXiv:1704.04398v2 numbering).
- Y. Lin, L. Lu, and S.-T. Yau, [Ricci curvature of graphs](https://doi.org/10.2748/tmj/1325886283), *Tohoku Mathematical Journal* 63 (2011), 605–627, Lemma 2.1.
