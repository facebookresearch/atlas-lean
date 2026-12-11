# Kantorovich duality and universal bounds for Ollivier–Ricci graph curvature

On a locally finite simple graph, Ollivier–Ricci edge curvature admits a Kantorovich–Rubinstein dual over $1$-Lipschitz potentials, always lies in $[-2(1 - \alpha), 1]$, and is bounded below in terms of local triangles via the Jost–Liu inequality.

Let $G = (V, E)$ be a locally finite simple connected graph without isolated vertices, let $u \sim v$ be an edge ($d_G(u, v) = 1$), and let $\alpha \in [0, 1)$.

**Kantorovich–Rubinstein dual.** Because $m_u^\alpha$ and $m_v^\alpha$ have finite support in the closed $1$-balls around $u$ and $v$, the [Kantorovich–Rubinstein formula](../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md) gives

$$\kappa_\alpha(u, v) = 1 - \sup_{\substack{\psi \colon V \to \mathbb{R} \\ |\psi(x) - \psi(y)| \le d_G(x, y)}} \left(\sum_{z \in V} \psi(z)\, m_u^\alpha(z) - \sum_{z \in V} \psi(z)\, m_v^\alpha(z)\right),$$

and the supremum is attained by an integer-valued $1$-Lipschitz potential $\psi$ determined by its values on the closed $1$-neighborhood of $\{u, v\}$ (Bourne–Cushing–Liu–Münch–Peyerimhoff 2018, Lemma 3.3).

**Universal bounds.** Since $W_1 \ge 0$ and moving mass $\alpha$ from $u$ to $v$ (cost $\alpha$) and mass $1 - \alpha$ from $N(u)$ to $N(v)$ (maximum distance $3$) yields $W_1(m_u^\alpha, m_v^\alpha) \le \alpha + 3(1 - \alpha) = 3 - 2\alpha$, every edge satisfies

$$-2(1 - \alpha) \le \kappa_\alpha(u, v) \le 1.$$

**Jost–Liu triangle lower bound.** Let $d_u = \deg(u) \ge 1$, $d_v = \deg(v) \ge 1$, and let $\#(u, v) = |N(u) \cap N(v)|$ be the number of triangles containing $\{u, v\}$. For the non-lazy walk ($\alpha = 0$),

$$\kappa_0(u, v) \ge -\left(1 - \frac{1}{d_u} - \frac{1}{d_v} - \frac{\#(u, v)}{\min(d_u, d_v)}\right)_+ - \left(1 - \frac{1}{d_u} - \frac{1}{d_v} - \frac{\#(u, v)}{\max(d_u, d_v)}\right)_+ + \frac{\#(u, v)}{\max(d_u, d_v)},$$

where $(t)_+ = \max(t, 0)$, with equality achieved on trees (where $\#(u, v) = 0$ and $\kappa_0(u, v) = -2 + 2/d_u + 2/d_v$ whenever $d_u, d_v \ge 2$).

## Depends on

- [Ollivier–Ricci coarse curvature of a Markov chain and graph](ollivier-ricci-curvature.md)
- [Kantorovich–Rubinstein formula](../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md)

## Proof depends on

- [Ollivier–Ricci coarse curvature of a Markov chain and graph](ollivier-ricci-curvature.md)
- [Kantorovich–Rubinstein formula](../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md)
- [Kantorovich duality on compact metric spaces](../../../../MeasureTheory/optimal-transport/kantorovich-duality/kantorovich-duality-compact.md)

## Sources

- Y. Ollivier, [Ricci curvature of Markov chains on metric spaces](https://doi.org/10.1016/j.jfa.2008.11.001), *Journal of Functional Analysis* 256 (2009), 810–864, §1.1 (Definition 3) and §2.
- D. P. Bourne, D. Cushing, S. Liu, F. Münch, and N. Peyerimhoff, [Ollivier–Ricci idleness functions of graphs](https://doi.org/10.1016/j.aam.2018.04.006), *Advances in Applied Mathematics* 99 (2018), 160–182, Lemma 3.3.
- J. Jost and S. Liu, [Ollivier's Ricci curvature, local clustering and curvature-dimension inequalities on graphs](https://doi.org/10.1007/s00454-013-9558-1), *Discrete & Computational Geometry* 51 (2014), 300–322, Theorem 3 (p. 305).
