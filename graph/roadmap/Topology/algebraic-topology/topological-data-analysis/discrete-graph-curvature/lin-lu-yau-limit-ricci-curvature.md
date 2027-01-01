# Lin–Lu–Yau limit Ricci curvature of a graph

The Lin–Lu–Yau Ricci curvature of two distinct vertices $x$ and $y$ in a connected locally finite graph is the idleness-free limit $\kappa_{\mathrm{LLY}}(x, y) = \lim_{\alpha \to 1^-} \kappa_\alpha(x, y)/(1 - \alpha)$, eliminating dependence on the lazy-walk parameter $\alpha$.

Let $G = (V, E)$ be a locally finite simple connected graph without isolated vertices, endowed with shortest-path distance $d_G$. For any two distinct vertices $x, y \in V$ ($d_G(x, y) \ge 1$), by Lin–Lu–Yau (2011, Lemma 2.1), the function $\alpha \mapsto \kappa_\alpha(x, y)$ is concave on $[0, 1]$ with $\kappa_1(x, y) = 0$, so the ratio $\kappa_\alpha(x, y) / (1 - \alpha)$ is nondecreasing in $\alpha \in [0, 1)$ and bounded above by $2$ (for edges, [concavity and piecewise linearity of the idleness function](ollivier-ricci-idleness-concavity.md) further yields attainment at $\alpha = 1/2$). The *Lin–Lu–Yau Ricci curvature* is the well-defined limit

$$\kappa_{\mathrm{LLY}}(x, y) = \lim_{\alpha \to 1^-} \frac{\kappa_\alpha(x, y)}{1 - \alpha} \in [-2, 2].$$

By the locality property of coarse curvature along shortest paths (Ollivier 2009, Proposition 19; Lin–Lu–Yau 2011, Lemma 2.3), if $\kappa_{\mathrm{LLY}}(u, v) \ge k_0$ for all edges $u \sim v$, then $\kappa_{\mathrm{LLY}}(x, y) \ge k_0$ for all distinct pairs $x, y \in V$. For every edge $u \sim v$, $\kappa_{\mathrm{LLY}}(u, v) = 2\kappa_{1/2}(u, v)$ (Bourne et al. 2018, arXiv:1704.04398v2 Remark 5.4) and $\kappa_0(u, v) \le \kappa_{\mathrm{LLY}}(u, v) \le \kappa_0(u, v) + 2/\max(\deg(u), \deg(v))$ (Theorem 5.5), with $\kappa_{\mathrm{LLY}}(u, v) = \kappa_0(u, v)$ when $\alpha \mapsto \kappa_\alpha(u, v)$ is linear on $[0, 1]$.

## Depends on

- [Alpha-lazy Ollivier–Ricci curvature of a graph](ollivier-ricci-curvature.md)
- [Concavity and piecewise linearity of the Ollivier–Ricci idleness function](ollivier-ricci-idleness-concavity.md)

## Proof depends on

- [Concavity and piecewise linearity of the Ollivier–Ricci idleness function](ollivier-ricci-idleness-concavity.md)

## Sources

- Y. Lin, L. Lu, and S.-T. Yau, [Ricci curvature of graphs](https://doi.org/10.2748/tmj/1325886283), *Tohoku Mathematical Journal* 63 (2011), 605–627, §2, Definition 2.1 and Lemmas 2.1 and 2.3.
- Y. Ollivier, [Ricci curvature of Markov chains on metric spaces](https://doi.org/10.1016/j.jfa.2008.11.001), *Journal of Functional Analysis* 256 (2009), 810–864, Proposition 19.
- D. P. Bourne, D. Cushing, S. Liu, F. Münch, and N. Peyerimhoff, [Ollivier–Ricci idleness functions of graphs](https://doi.org/10.1137/17M1134469), *SIAM Journal on Discrete Mathematics* 32(2) (2018), 1408–1424 ([arXiv:1704.04398v2](https://arxiv.org/abs/1704.04398v2)), Remark 5.4 and Theorem 5.5 (arXiv:1704.04398v2 numbering).
