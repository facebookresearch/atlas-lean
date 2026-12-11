# Worked capstone: exact Ollivier–Ricci curvature on K₄, C₄, and the 3-regular tree T₃

For the non-lazy uniform random walk ($\alpha = 0$), the exact Ollivier–Ricci edge curvature is $+2/3$ on the complete graph $K_4$, $0$ on the $4$-cycle $C_4$, and $-2/3$ on the infinite $3$-regular tree $T_3$, while the $\alpha$-lazy curves yield exact piecewise-linear formulas and Lin–Lu–Yau limits $+4/3$, $+1$, and $-2/3$.

Let $\{u, v\}$ be an edge ($d_G(u, v) = 1$) in each of the three canonical model graphs $K_4$, $C_4$, and $T_3$, and let $m_x^\alpha = \alpha\delta_x + \frac{1 - \alpha}{\deg(x)}\sum_{z \sim x}\delta_z$ for $\alpha \in [0, 1)$.

**1. Complete graph $K_4$ (positive curvature, $\deg = 3$).** Label vertices $\{u, v, w_1, w_2\}$. The measures $m_u^\alpha$ and $m_v^\alpha$ assign identical mass $(1 - \alpha)/3$ to both shared neighbors $w_1, w_2$; on $\{u, v\}$ the net mass imbalance is $|\alpha - (1 - \alpha)/3| = |4\alpha - 1|/3$ across distance $1$. Matching the shared mass on $w_1, w_2$ at cost $0$ and transporting $|4\alpha - 1|/3$ across $\{u, v\}$ (certified by $\psi(u) = 1$, $\psi(v) = \psi(w_1) = \psi(w_2) = 0$ for $\alpha \ge 1/4$, and by $-\psi$ for $\alpha \le 1/4$) gives

$$W_1(m_u^\alpha, m_v^\alpha) = \frac{|4\alpha - 1|}{3}, \qquad \kappa_\alpha(K_4) = 1 - \frac{|4\alpha - 1|}{3}.$$

In particular, $\kappa_0(K_4) = +2/3 > 0$, $\kappa_{1/4}(K_4) = 1$, $\kappa_{1/2}(K_4) = +2/3 > 0$, and $\kappa_{\mathrm{LLY}}(K_4) = \lim_{\alpha \to 1^-} \kappa_\alpha / (1 - \alpha) = +4/3$, attaining exact equality in [discrete Lichnerowicz](discrete-lichnerowicz-spectral-gap-bound.md) ($\lambda_1(\Delta_{\mathrm{rw}}(K_4)) = 4/3$).

**2. Four-cycle $C_4$ (zero non-lazy curvature, $\deg = 2$).** Label $C_4$ cyclically as $u - v - w - z - u$. Then $m_u^\alpha = \alpha\delta_u + \frac{1 - \alpha}{2}(\delta_v + \delta_z)$ and $m_v^\alpha = \alpha\delta_v + \frac{1 - \alpha}{2}(\delta_u + \delta_w)$. Mass $(1 - \alpha)/2$ transports along the parallel edge $z \to w$ at distance $1$, while the imbalance on $\{u, v\}$ is $|\alpha - (1 - \alpha)/2| = |3\alpha - 1|/2$ across distance $1$ (certified by $1$-Lipschitz potentials $\psi = (0, 1, 0, 1)$ for $\alpha \le 1/3$ and $\psi = (1, 0, -1, 0)$ for $\alpha \ge 1/3$), yielding

$$W_1(m_u^\alpha, m_v^\alpha) = \frac{1 - \alpha}{2} + \frac{|3\alpha - 1|}{2}, \qquad \kappa_\alpha(C_4) = \min(2\alpha,\; 1 - \alpha).$$

Thus for the non-lazy walk $\kappa_0(C_4) = 0$, whereas lazy walks yield $\kappa_{1/3}(C_4) = 2/3$, $\kappa_{1/2}(C_4) = +1/2$, and $\kappa_{\mathrm{LLY}}(C_4) = +1$ (again attaining exact equality in discrete Lichnerowicz since $\lambda_1(\Delta_{\mathrm{rw}}(C_4)) = 1$).

**3. Infinite $3$-regular tree $T_3$ (negative curvature, $\deg = 3$).** Let $N(u) = \{v, a_1, a_2\}$ and $N(v) = \{u, b_1, b_2\}$. Every $a_i$ has distance $3$ to every $b_j$ and distance $2$ to $v$. Using the $1$-Lipschitz potential $\psi(a_1) = \psi(a_2) = 2$, $\psi(u) = 1$, $\psi(v) = 0$, $\psi(b_1) = \psi(b_2) = -1$ gives

$$W_1(m_u^\alpha, m_v^\alpha) \ge 2\cdot\frac{2(1 - \alpha)}{3} + 1\cdot\left(\alpha - \frac{1 - \alpha}{3}\right) - (-1)\cdot\frac{2(1 - \alpha)}{3} = 1 + \frac{2}{3}(1 - \alpha).$$

Write $p = (1 - \alpha)/3$. This lower bound is matched by an explicit optimal coupling in both regimes: for $\alpha \le 1/4$ (so $\alpha \le p$), keep mass $\alpha$ stationary at $u$ and at $v$, move $p - \alpha$ from $a_1 \to u$ (distance $1$) and $p - \alpha$ from $v \to b_1$ (distance $1$), move $\alpha$ from $a_1 \to b_1$ (distance $3$), and move $p$ from $a_2 \to b_2$ (distance $3$), giving total cost $2(p - \alpha) + 3\alpha + 3p = 5p + \alpha = 1 + \frac{2}{3}(1 - \alpha)$; for $\alpha \ge 1/4$ (so $\alpha \ge p$), keep mass $p$ stationary at $u$ and at $v$, move $\alpha - p$ from $u \to v$ (distance $1$), and move $p$ each from $a_1 \to b_1$ and $a_2 \to b_2$ (distance $3$), giving total cost $(\alpha - p) + 6p = 5p + \alpha = 1 + \frac{2}{3}(1 - \alpha)$. Therefore, for every $\alpha \in [0, 1)$,

$$W_1(m_u^\alpha, m_v^\alpha) = 1 + \frac{2}{3}(1 - \alpha), \qquad \kappa_\alpha(T_3) = -\frac{2}{3}(1 - \alpha).$$

Hence $\kappa_0(T_3) = -2/3 < 0$, $\kappa_{1/2}(T_3) = -1/3 < 0$, and $\kappa_{\mathrm{LLY}}(T_3) = -2/3 < 0$.

## Depends on

- [Ollivier–Ricci coarse curvature of a Markov chain and graph](ollivier-ricci-curvature.md)
- [Kantorovich duality and universal bounds for Ollivier–Ricci graph curvature](ollivier-ricci-kantorovich-duality-and-bounds.md)
- [Concavity and piecewise linearity of the Ollivier–Ricci idleness function](ollivier-ricci-idleness-concavity.md)
- [Lin–Lu–Yau limit Ricci curvature of a graph](lin-lu-yau-limit-ricci-curvature.md)
- [Discrete Lichnerowicz spectral-gap theorem for graph curvature](discrete-lichnerowicz-spectral-gap-bound.md)

## Proof depends on

- [Kantorovich duality and universal bounds for Ollivier–Ricci graph curvature](ollivier-ricci-kantorovich-duality-and-bounds.md)
- [Concavity and piecewise linearity of the Ollivier–Ricci idleness function](ollivier-ricci-idleness-concavity.md)
- [Lin–Lu–Yau limit Ricci curvature of a graph](lin-lu-yau-limit-ricci-curvature.md)

## Sources

- Y. Lin, L. Lu, and S.-T. Yau, [Ricci curvature of graphs](https://doi.org/10.2748/tmj/1325886283), *Tohoku Mathematical Journal* 63 (2011), 605–627, §2 (Examples 1–3 for complete graphs $K_n$, cycles $C_n$, and trees).
- J. Jost and S. Liu, [Ollivier's Ricci curvature, local clustering and curvature-dimension inequalities on graphs](https://doi.org/10.1007/s00454-013-9558-1), *Discrete & Computational Geometry* 51 (2014), 300–322, §1 (complete-graph remark after Theorem 1) and §3 (Theorem 3 and discussion of Theorem 2 for trees).
- D. P. Bourne, D. Cushing, S. Liu, F. Münch, and N. Peyerimhoff, [Ollivier–Ricci idleness functions of graphs](https://doi.org/10.1016/j.aam.2018.04.006), *Advances in Applied Mathematics* 99 (2018), 160–182, §1 (explicit $\alpha$-idleness function for $C_4$) and §4–§5 (piecewise-linear structure of $\kappa_\alpha$ on general graphs).
