# DTM support approximation and Wasserstein contamination stability

For an $(a, b)$-standard probability measure supported on a compact set $K \subset \mathbb{R}^d$, the DTM function approximates the distance $d_K$ uniformly to order $(m_0 / a)^{1/b}$ (hence $O(\sqrt{m_0})$ for $b = 2$), and under contamination $\tilde{\mu} = (1 - \varepsilon)\mu + \varepsilon\nu_{\mathrm{out}}$ the diagram shift is controlled by $m_0^{-1/2} W_2(\mu, \tilde{\mu})$.

Let $\mu$ be a Borel probability measure supported on a compact set $K \subset \mathbb{R}^d$, and suppose $\mu$ is $(a, b)$-standard for constants $a > 0$, $b > 0$, and $r_0 > 0$: for every $x \in K$ and every $r \in (0, r_0]$, $\mu(\bar{B}(x, r)) \ge \min(a r^b, 1)$.

**Support approximation (Chazal–Cohen-Steiner–Mérigot 2011, Corollary 3.6).** For every $m_0 \in (0, \min(1, a r_0^b)]$, the [distance-to-a-measure function](distance-to-a-measure.md) satisfies

$$d_K(x) \le d_{\mu, m_0}(x) \le d_K(x) + \left(\frac{m_0}{a}\right)^{1/b} \qquad \text{for all } x \in \mathbb{R}^d.$$

Whenever $d_K$ has q-tame sublevel-set persistence (for example, when $K$ is a compact submanifold or finite union of simplices), [sublevel-set bottleneck stability](../persistence-stability-and-filtrations/sublevel-set-bottleneck-stability.md) yields

$$d_B\bigl(\mathrm{Dgm}_k(d_{\mu, m_0}), \mathrm{Dgm}_k(d_K)\bigr) \le \left(\frac{m_0}{a}\right)^{1/b},$$

which scales as $O(\sqrt{m_0})$ for $b = 2$.

**Outlier contamination stability.** Let $\tilde{\mu} = (1 - \varepsilon)\mu + \varepsilon\nu_{\mathrm{out}}$ where $\nu_{\mathrm{out}}$ is an outlier probability measure supported in a bounded region $A \subset \mathbb{R}^d$ at maximum distance $R_A = \sup_{y \in A, z \in K} \|y - z\|_2 < \infty$ and $\varepsilon \in [0, 1)$. Then $W_2(\mu, \tilde{\mu}) \le \sqrt{\varepsilon}\, R_A$, so [DTM Wasserstein stability](dtm-wasserstein-stability.md) bounds the uniform and persistence-diagram perturbations by

$$d_B\bigl(\mathrm{Dgm}_k(d_{\mu, m_0}), \mathrm{Dgm}_k(d_{\tilde{\mu}, m_0})\bigr) \le \|d_{\mu, m_0} - d_{\tilde{\mu}, m_0}\|_\infty \le \sqrt{\frac{\varepsilon}{m_0}}\, R_A,$$

which remains bounded by $O(\sqrt{m_0})$ whenever $\varepsilon R_A^2 = O(m_0^2)$, and moreover satisfies the outlier-independent global bounds $\sqrt{1 - \varepsilon/m_0}\, d_K(x) \le d_{\tilde{\mu}, m_0}(x) \le d_{\mu, m_0/(1 - \varepsilon)}(x)$ for all $x \in \mathbb{R}^d$ whenever $\varepsilon < m_0 \le 1 - \varepsilon$.

## Depends on

- [Distance-to-a-measure function](distance-to-a-measure.md)
- [Wasserstein stability of distance-to-a-measure persistence](dtm-wasserstein-stability.md)

## Proof depends on

- [Distance-to-a-measure function](distance-to-a-measure.md)
- [Wasserstein stability of distance-to-a-measure persistence](dtm-wasserstein-stability.md)
- [Sublevel-set persistence bottleneck stability](../persistence-stability-and-filtrations/sublevel-set-bottleneck-stability.md)

## Sources

- F. Chazal, D. Cohen-Steiner, and Q. Mérigot, [Geometric inference for probability measures](https://doi.org/10.1007/s10208-011-9098-0), *Foundations of Computational Mathematics* 11 (2011), 733–751, Theorem 3.5, Corollary 3.6, and §4.3.
- F. Chazal, B. T. Fasy, F. Lecci, B. Michel, A. Rinaldo, and L. Wasserman, [Robust topological inference: distance to a measure and kernel distance](https://www.jmlr.org/papers/v18/15-484.html), *Journal of Machine Learning Research* 18(159) (2017), 1–40, §2.2, Theorem 3, and Lemma 4.
- L. Guibas, Q. Mérigot, and D. Morozov, [Witnessed $k$-distance](https://doi.org/10.1007/s00454-012-9465-x), *Discrete & Computational Geometry* 49 (2013), 22–45, §2.
