# Benamou–Brenier dynamic fluid formulation of $W_2^2$

The squared $2$-Wasserstein distance between $\mu_0, \mu_1 \in \mathcal{P}_2(\mathbb{R}^d)$ equals the minimum total kinetic energy $\int_0^1 \int_{\mathbb{R}^d} |v_t(x)|^2\, d\rho_t(x)\, dt$ over all weak solutions of the continuity equation connecting $\mu_0$ to $\mu_1$, turning optimal transport into a convex fluid mechanics problem.

**Theorem (Benamou–Brenier, 2000).** Let $\mu_0, \mu_1 \in \mathcal{P}_2(\mathbb{R}^d)$. Then

$$
W_2^2(\mu_0, \mu_1) = \min \left\{ \mathcal{B}(\rho, m) : \rho = dt \otimes \rho_t,\ (\rho_t, m) \text{ solves } \partial_t \rho_t + \nabla \cdot m_t = 0 \text{ on } (0, 1) \times \mathbb{R}^d,\ \rho_0 = \mu_0,\ \rho_1 = \mu_1 \right\},
$$

where the minimum is attained by the [McCann displacement interpolation](mccann-displacement-interpolation.md) $\rho_t = ((1 - t)\pi_1 + t\pi_2)_\# \pi$ (for any quadratic optimal plan $\pi \in \Pi(\mu_0, \mu_1)$) with momentum $m_t = ((1 - t)\pi_1 + t\pi_2)_\#((y - x)\pi)$, for which $\mathcal{B}(\rho, m) = \int_0^1 \int_{\mathbb{R}^d} |v_t(x)|^2\, d\rho_t(x)\, dt = W_2^2(\mu_0, \mu_1)$.

**Proof sketch.** For $\min \le W_2^2$, given any optimal plan $\pi$ for $W_2^2(\mu_0, \mu_1)$, the McCann interpolation $\rho_t$ with momentum $m_t(\phi) = \iint \phi((1-t)x + ty)(y - x)\, d\pi(x, y)$ satisfies the continuity equation by the fundamental theorem of calculus along straight lines, and Jensen's inequality gives $\mathcal{B}(\rho, m) \le \iint |y - x|^2\, d\pi = W_2^2(\mu_0, \mu_1)$. For $W_2^2 \le \text{action}$, given any feasible finite-action pair $(\rho, m)$ with velocity $v_t = dm_t / d\rho_t$, Ambrosio's superposition principle yields a path measure $\eta \in \mathcal{P}(AC^2([0, 1]; \mathbb{R}^d))$ with $(e_0, e_1)_\# \eta \in \Pi(\mu_0, \mu_1)$, and Cauchy–Schwarz along paths gives $W_2^2(\mu_0, \mu_1) \le \int |\gamma(1) - \gamma(0)|^2\, d\eta(\gamma) \le \int \int_0^1 |\dot\gamma(t)|^2\, dt\, d\eta(\gamma) = \mathcal{B}(\rho, m)$.

## Depends on

- [Wasserstein distance](../wasserstein-distances/wasserstein-distance/wasserstein.md)
- [McCann's displacement interpolation of probability measures](mccann-displacement-interpolation.md)
- [Weak solutions of the continuity equation in probability spaces](continuity-equation-weak-solutions.md)
- [Benamou–Brenier kinetic action functional](benamou-brenier-action-functional.md)

## Proof depends on

- [McCann's displacement interpolation of probability measures](mccann-displacement-interpolation.md)
- [Displacement interpolation is a constant-speed Wasserstein geodesic](wasserstein-constant-speed-geodesics.md)
- [Ambrosio's superposition principle for the continuity equation](superposition-principle-continuity-equation.md)
- [Benamou–Brenier kinetic action functional](benamou-brenier-action-functional.md)

## Sources

- J.-D. Benamou and Y. Brenier, [*A computational fluid mechanics solution to the Monge–Kantorovich mass transfer problem*](https://doi.org/10.1007/s002110050002), Numer. Math. 84(3) (2000), 375–393: Section 2.
- F. Santambrogio, [*Optimal Transport for Applied Mathematicians*](https://doi.org/10.1007/978-3-319-20828-2), Birkhäuser, 2015: Section 5.3.2, Theorem 5.28.
- L. Ambrosio, N. Gigli, and G. Savaré, [*Gradient Flows in Metric Spaces and in the Space of Probability Measures*](https://doi.org/10.1007/978-3-7643-8722-8), 2nd ed., Birkhäuser, 2008: Chapter 8, Theorem 8.3.1.
