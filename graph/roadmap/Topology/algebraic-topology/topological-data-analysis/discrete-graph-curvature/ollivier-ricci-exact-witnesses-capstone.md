# Worked capstone: exact Ollivier–Ricci curvature on K₄, C₄, and the 3-regular tree T₃

For the non-lazy uniform random walk ($\alpha = 0$), the exact Ollivier–Ricci edge curvature is $+2/3$ on the complete graph $K_4$, $0$ on the $4$-cycle $C_4$, and $-2/3$ on the infinite $3$-regular tree $T_3$, while the $\alpha$-lazy idleness curves yield exact piecewise-linear formulas and Lin–Lu–Yau limits $+4/3$, $+1$, and $-2/3$.

Let $\{u, v\}$ be an edge ($d_G(u, v) = 1$) in each of the three canonical regular model graphs $K_4$, $C_4$, and $T_3$, and let $m_x^\alpha = \alpha\delta_x + \frac{1 - \alpha}{\deg(x)}\sum_{z \sim x}\delta_z$ for $\alpha \in [0, 1)$. Because each graph is $d$-regular ($\deg(u) = \deg(v) = d$), Bourne et al. (2018, arXiv:1704.04398v2, Theorem 5.3) determine the entire idleness function $\alpha \mapsto \kappa_\alpha(u, v)$ on $[0, 1]$ from $\kappa_0(u, v)$ and $\kappa_{\mathrm{LLY}}(u, v)$: $\kappa_\alpha = (d\,\kappa_{\mathrm{LLY}} - (d + 1)\kappa_0)\alpha + \kappa_0$ on $[0, 1/(d + 1)]$ and $\kappa_\alpha = (1 - \alpha)\kappa_{\mathrm{LLY}}$ on $[1/(d + 1), 1]$.

**1. Complete graph $K_4$ (positive curvature, $d = 3$).** By Jost–Liu (2014, §1, complete-graph remark after Theorem 1), Lin–Lu–Yau (2011, §2, Example 1), and Bourne et al. (arXiv:1704.04398v2, Theorem 5.3), $\kappa_0(K_4) = (4 - 2)/(4 - 1) = +2/3$ and $\kappa_{\mathrm{LLY}}(K_4) = 4/(4 - 1) = +4/3$, yielding for every $\alpha \in [0, 1)$

$$W_1(m_u^\alpha, m_v^\alpha) = \frac{|4\alpha - 1|}{3}, \qquad \kappa_\alpha(K_4) = 1 - \frac{|4\alpha - 1|}{3},$$

with $\kappa_0(K_4) = +2/3 > 0$, $\kappa_{1/4}(K_4) = 1$, $\kappa_{1/2}(K_4) = +2/3 > 0$, and $\kappa_{\mathrm{LLY}}(K_4) = +4/3$.

**2. Four-cycle $C_4$ (zero non-lazy curvature, $d = 2$).** By Lin–Lu–Yau (2011, §2, Example 2) and Bourne et al. (2018, arXiv:1704.04398v2, §1 and Theorem 5.3), $\kappa_0(C_4) = 0$ and $\kappa_{\mathrm{LLY}}(C_4) = +1$, yielding for every $\alpha \in [0, 1)$

$$W_1(m_u^\alpha, m_v^\alpha) = \frac{1 - \alpha}{2} + \frac{|3\alpha - 1|}{2}, \qquad \kappa_\alpha(C_4) = \min(2\alpha,\; 1 - \alpha),$$

with $\kappa_0(C_4) = 0$, $\kappa_{1/3}(C_4) = 2/3$, $\kappa_{1/2}(C_4) = +1/2$, and $\kappa_{\mathrm{LLY}}(C_4) = +1$.

**3. Infinite $3$-regular tree $T_3$ (negative curvature, $d = 3$).** By Jost–Liu (2014, §3, Theorem 3 and discussion of Theorem 2 for trees), Lin–Lu–Yau (2011, §2, Example 3), and Bourne et al. (arXiv:1704.04398v2, Theorem 5.3), $\kappa_0(T_3) = -2 + 2/3 + 2/3 = -2/3$ and $\kappa_{\mathrm{LLY}}(T_3) = -2/3$, yielding for every $\alpha \in [0, 1)$

$$W_1(m_u^\alpha, m_v^\alpha) = 1 + \frac{2}{3}(1 - \alpha), \qquad \kappa_\alpha(T_3) = -\frac{2}{3}(1 - \alpha),$$

with $\kappa_0(T_3) = -2/3 < 0$, $\kappa_{1/2}(T_3) = -1/3 < 0$, and $\kappa_{\mathrm{LLY}}(T_3) = -2/3 < 0$.

## Depends on

- [Alpha-lazy Ollivier–Ricci curvature of a graph](ollivier-ricci-curvature.md)
- [Kantorovich duality and universal bounds for Ollivier–Ricci graph curvature](ollivier-ricci-kantorovich-duality-and-bounds.md)
- [Concavity and piecewise linearity of the Ollivier–Ricci idleness function](ollivier-ricci-idleness-concavity.md)
- [Lin–Lu–Yau limit Ricci curvature of a graph](lin-lu-yau-limit-ricci-curvature.md)

## Proof depends on

- [Kantorovich duality and universal bounds for Ollivier–Ricci graph curvature](ollivier-ricci-kantorovich-duality-and-bounds.md)
- [Concavity and piecewise linearity of the Ollivier–Ricci idleness function](ollivier-ricci-idleness-concavity.md)
- [Lin–Lu–Yau limit Ricci curvature of a graph](lin-lu-yau-limit-ricci-curvature.md)

## Sources

- Y. Lin, L. Lu, and S.-T. Yau, [Ricci curvature of graphs](https://doi.org/10.2748/tmj/1325886283), *Tohoku Mathematical Journal* 63 (2011), 605–627, §2 (Examples 1–3 for complete graphs $K_n$, cycles $C_n$, and trees).
- J. Jost and S. Liu, [Ollivier's Ricci curvature, local clustering and curvature-dimension inequalities on graphs](https://doi.org/10.1007/s00454-013-9558-1), *Discrete & Computational Geometry* 51 (2014), 300–322, §1 (complete-graph remark after Theorem 1) and §3 (Theorem 3 and discussion of Theorem 2 for trees).
- D. P. Bourne, D. Cushing, S. Liu, F. Münch, and N. Peyerimhoff, [Ollivier–Ricci idleness functions of graphs](https://doi.org/10.1137/17M1134469), *SIAM Journal on Discrete Mathematics* 32(2) (2018), 1408–1424 ([arXiv:1704.04398v2](https://arxiv.org/abs/1704.04398v2)), §1 (explicit $\alpha$-idleness function for $C_4$) and Theorem 5.3 (regular-graph $\alpha$-idleness formula, arXiv:1704.04398v2 numbering).
