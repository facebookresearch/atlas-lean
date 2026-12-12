# Benamou–Brenier kinetic action functional

The Benamou–Brenier action functional $\mathcal{B}(\rho, m)$ is the jointly convex, positively $1$-homogeneous, weakly-$*$ lower semicontinuous measure-valued kinetic energy obtained by dualizing $\frac{|m|^2}{\rho}$ over the parabolic constraint set $a + \frac{1}{4}|b|^2 \le 0$.

Let $\Omega \subseteq \mathbb{R}^d$ be a nonempty closed convex domain (such as $\mathbb{R}^d$ or a compact convex body), and let $Q := [0, 1] \times \Omega$. Define the closed convex set $K \subset \mathbb{R} \times \mathbb{R}^d$ by

$$
K := \left\{ (a, b) \in \mathbb{R} \times \mathbb{R}^d : a + \frac{1}{4}|b|^2 \le 0 \right\},
$$

whose support function $\Phi : \mathbb{R} \times \mathbb{R}^d \to [0, \infty]$ is $\Phi(r, w) := \sup_{(a, b) \in K} (a r + b \cdot w) = |w|^2 / r$ for $r > 0$, $0$ for $(r, w) = (0, 0)$, and $+\infty$ otherwise.

For any pair $(\rho, m) \in \mathcal{M}(Q) \times \mathcal{M}(Q; \mathbb{R}^d)$ of finite Radon measures on $Q$, the **Benamou–Brenier kinetic action functional** is defined by duality as

$$
\mathcal{B}(\rho, m) := \sup \left\{ \int_Q a\, d\rho + \int_Q b \cdot dm : (a, b) \in C_b(Q; \mathbb{R} \times \mathbb{R}^d),\ (a(t, x), b(t, x)) \in K \text{ on } Q \right\} \in [0, \infty].
$$

**Properties:** $\mathcal{B}$ is jointly convex, positively $1$-homogeneous, and weakly-$*$ lower semicontinuous on $\mathcal{M}(Q) \times \mathcal{M}(Q; \mathbb{R}^d)$. Moreover, $\mathcal{B}(\rho, m) < \infty$ implies $\rho \ge 0$ and $m \ll \rho$ with Radon–Nikodym velocity $v = dm / d\rho$, in which case $\mathcal{B}(\rho, m) = \int_Q |v|^2\, d\rho$; in particular, when $\rho = dt \otimes \rho_t$ is a time-disintegrated curve of measures, $\mathcal{B}(\rho, m) = \int_0^1 \int_\Omega |v_t(x)|^2\, d\rho_t(x)\, dt$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J.-D. Benamou and Y. Brenier, [*A computational fluid mechanics solution to the Monge–Kantorovich mass transfer problem*](https://doi.org/10.1007/s002110050002), Numer. Math. 84(3) (2000), 375–393: Section 2.
- F. Santambrogio, [*Optimal Transport for Applied Mathematicians*](https://doi.org/10.1007/978-3-319-20828-2), Birkhäuser, 2015: Section 5.3.1, Proposition 5.18.
