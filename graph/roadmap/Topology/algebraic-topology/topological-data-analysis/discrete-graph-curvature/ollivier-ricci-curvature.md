# Alpha-lazy Ollivier–Ricci curvature of a graph

On a locally finite simple graph without isolated vertices, the $\alpha$-lazy Ollivier–Ricci curvature $\kappa_\alpha(u, v)$ specializes coarse Ricci curvature to the one-parameter family of $\alpha$-lazy simple random walks $m_x^\alpha$ ($\alpha \in [0, 1)$) under shortest-path hop distance.

Let $G = (V, E)$ be a locally finite simple connected graph without isolated vertices, endowed with the shortest-path hop distance $d_G$. For an idleness parameter $\alpha \in [0, 1)$, the *$\alpha$-lazy simple random walk* kernel at $x \in V$ is

$$m_x^\alpha(z) = \begin{cases} \alpha & \text{if } z = x, \\ \dfrac{1 - \alpha}{\deg(x)} & \text{if } z \sim x, \\ 0 & \text{otherwise,} \end{cases}$$

where $\deg(x) \ge 1$ is the degree of $x$ (the case $\alpha = 1/2$ is the standard [lazy random walk](../../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/expander-graphs/lazy-walk.md), and $\kappa_{1/2}(u, v) \ge 0$ for all edges is [non-negative Ollivier–Ricci curvature](../../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/expander-graphs/is-nonnegatively-curved.md)). For any two distinct vertices $x, y \in V$, the *$\alpha$-lazy Ollivier–Ricci curvature* $\kappa_\alpha(x, y)$ is the [Ollivier–Ricci coarse curvature](../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/wasserstein-curvature-and-mcmc-couplings/ollivier-ricci-coarse-curvature.md) of the Markov kernel $(m_z^\alpha)_{z \in V}$ along $(x, y)$:

$$\kappa_\alpha(x, y) = 1 - \frac{W_1(m_x^\alpha, m_y^\alpha)}{d_G(x, y)},$$

which simplifies along an edge $u \sim v$ ($d_G(u, v) = 1$) to $\kappa_\alpha(u, v) = 1 - W_1(m_u^\alpha, m_v^\alpha)$.

## Depends on

- [Ollivier–Ricci coarse curvature of a Markov kernel](../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/wasserstein-curvature-and-mcmc-couplings/ollivier-ricci-coarse-curvature.md)
- [Wasserstein distance as an infimum over couplings](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-eq-i-inf.md)
- [Lazy random walk on a graph](../../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/expander-graphs/lazy-walk.md)
- [Non-negative Ollivier–Ricci curvature](../../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/expander-graphs/is-nonnegatively-curved.md)

## Proof depends on

None.

## Sources

- Y. Lin, L. Lu, and S.-T. Yau, [Ricci curvature of graphs](https://doi.org/10.2748/tmj/1325886283), *Tohoku Mathematical Journal* 63 (2011), 605–627, §1.
- D. P. Bourne, D. Cushing, S. Liu, F. Münch, and N. Peyerimhoff, [Ollivier–Ricci idleness functions of graphs](https://doi.org/10.1137/17M1134469), *SIAM Journal on Discrete Mathematics* 32(2) (2018), 1408–1424 ([arXiv:1704.04398v2](https://arxiv.org/abs/1704.04398v2)), §2 (arXiv:1704.04398v2 numbering).
- Y. Ollivier, [Ricci curvature of Markov chains on metric spaces](https://doi.org/10.1016/j.jfa.2008.11.001), *Journal of Functional Analysis* 256 (2009), 810–864, §1.1 (Example 4 in arXiv:math/0701886v4).
