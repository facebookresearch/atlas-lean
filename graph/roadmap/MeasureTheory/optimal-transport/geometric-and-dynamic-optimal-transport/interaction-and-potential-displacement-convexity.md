# Displacement convexity of potential and interaction energies

Along any McCann displacement interpolation $(\mu_t)_{t \in [0, 1]}$ in $\mathcal{P}_2(\mathbb{R}^d)$, the potential energy $\int V\, d\mu$ is $\lambda$-displacement convex whenever $V$ is $\lambda$-convex, and the pairwise interaction energy $\frac{1}{2} \iint W(x - y)\, d\mu(x)\, d\mu(y)$ is displacement convex whenever $W$ is convex.

**Theorem (McCann, 1997; Ambrosio–Gigli–Savaré, 2008).** Let $\mu_0, \mu_1 \in \mathcal{P}_2(\mathbb{R}^d)$, let $\pi \in \Pi(\mu_0, \mu_1)$ be a quadratic optimal transport plan, and let $\mu_t = ((1 - t)\pi_1 + t\pi_2)_\# \pi$ ($t \in [0, 1]$) be the corresponding McCann displacement interpolation.

1. **Potential energy:** Let $V : \mathbb{R}^d \to \mathbb{R} \cup \{+\infty\}$ be lower semicontinuous and $\lambda$-convex ($\lambda \in \mathbb{R}$, meaning $x \mapsto V(x) - \frac{\lambda}{2}|x|^2$ is convex), with $\mathcal{V}(\mu) := \int_{\mathbb{R}^d} V(x)\, d\mu(x)$ well-defined (e.g. $V(x) \ge -C(1 + |x|^2)$). Then for all $t \in [0, 1]$,

$$
\mathcal{V}(\mu_t) \le (1 - t) \mathcal{V}(\mu_0) + t \mathcal{V}(\mu_1) - \frac{\lambda}{2} t (1 - t) W_2^2(\mu_0, \mu_1).
$$

2. **Interaction energy:** Let $W : \mathbb{R}^d \to \mathbb{R} \cup \{+\infty\}$ be convex, even, and lower semicontinuous with $W(z) \ge -C(1 + |z|^2)$, and set $\mathcal{W}(\mu) := \frac{1}{2} \iint_{\mathbb{R}^d \times \mathbb{R}^d} W(x - y)\, d\mu(x)\, d\mu(y)$. Then $t \mapsto \mathcal{W}(\mu_t)$ is convex on $[0, 1]$. If $W$ is strictly convex and $\mathcal{W}(\mu_0), \mathcal{W}(\mu_1) < \infty$, the inequality is strict for $t \in (0, 1)$ unless $\mu_1$ is a rigid translation of $\mu_0$.

**Proof.** Writing $x_t := (1 - t) x + t y$ for $(x, y) \in \mathbb{R}^d \times \mathbb{R}^d$, $\lambda$-convexity of $V$ gives $V(x_t) \le (1 - t) V(x) + t V(y) - \frac{\lambda}{2} t(1 - t)|x - y|^2$. Integrating against the optimal plan $\pi$ and using $\int |x - y|^2\, d\pi = W_2^2(\mu_0, \mu_1)$ gives (1). For (2), integrating $W((1 - t)(x - x') + t(y - y')) \le (1 - t) W(x - x') + t W(y - y')$ against the product measure $\pi \otimes \pi$ yields $\mathcal{W}(\mu_t) \le (1 - t)\mathcal{W}(\mu_0) + t \mathcal{W}(\mu_1)$; when $W$ is strictly convex and $\mathcal{W}(\mu_0), \mathcal{W}(\mu_1) < \infty$, equality at $t \in (0, 1)$ forces $x - x' = y - y'$ for $(\pi \otimes \pi)$-a.e. $((x, y), (x', y'))$, i.e., $y - x$ is constant $\pi$-a.e.

## Depends on

- [McCann's displacement interpolation of probability measures](mccann-displacement-interpolation.md)
- [Displacement interpolation is a constant-speed Wasserstein geodesic](wasserstein-constant-speed-geodesics.md)

## Proof depends on

- [McCann's displacement interpolation of probability measures](mccann-displacement-interpolation.md)
- [Displacement interpolation is a constant-speed Wasserstein geodesic](wasserstein-constant-speed-geodesics.md)

## Sources

- R. J. McCann, [*A convexity principle for interacting gases*](https://doi.org/10.1006/aima.1997.1634), Adv. Math. 128(1) (1997), 153–179: Section 2 ($\lambda = 0$ and interaction energy).
- L. Ambrosio, N. Gigli, and G. Savaré, [*Gradient Flows in Metric Spaces and in the Space of Probability Measures*](https://doi.org/10.1007/978-3-7643-8722-8), 2nd ed., Birkhäuser, 2008: Chapter 9, Proposition 9.3.2 ($\lambda$-convex potential energy).
- C. Villani, [*Topics in Optimal Transportation*](https://doi.org/10.1090/gsm/058), AMS, 2003: Chapter 5, Theorem 5.15.
