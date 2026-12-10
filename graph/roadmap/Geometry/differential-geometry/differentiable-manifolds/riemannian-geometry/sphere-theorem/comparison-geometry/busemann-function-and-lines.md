# Geodesic rays, lines, and Busemann functions

A geodesic ray $\gamma : [0, \infty) \to M$ or line $\gamma : \mathbb{R} \to M$ minimizes distance globally on every compact subinterval. The Busemann function $b_\gamma(x) = \lim_{t \to \infty} (d(x, \gamma(t)) - t)$ is a well-defined $1$-Lipschitz function capturing asymptotic distance along a ray.

Let $(M, g)$ be a complete, connected smooth Riemannian manifold without boundary.

**Geodesic rays and lines.** A unit-speed geodesic $\gamma : [0, \infty) \to M$ is a **geodesic ray** if $d_g(\gamma(s), \gamma(t)) = |t - s|$ for all $s, t \ge 0$. A unit-speed geodesic $\gamma : \mathbb{R} \to M$ is a **geodesic line** if $d_g(\gamma(s), \gamma(t)) = |t - s|$ for all $s, t \in \mathbb{R}$.

**Busemann function.** For any geodesic ray $\gamma : [0, \infty) \to M$ and any $x \in M$, the function $t \mapsto d_g(x, \gamma(t)) - t$ is nonincreasing in $t$ and bounded below by $-d_g(x, \gamma(0))$ by the triangle inequality. Hence the **Busemann function**

$$b_\gamma(x) = \lim_{t \to \infty} \left(d_g(x, \gamma(t)) - t\right)$$

exists everywhere on $M$, is $1$-Lipschitz ($|b_\gamma(x) - b_\gamma(y)| \le d_g(x, y)$), and satisfies $b_\gamma(\gamma(s)) = -s$ for all $s \ge 0$. For a line with opposite ray $\gamma_-(t) = \gamma(-t)$, one has $b_\gamma(x) + b_{\gamma_-}(x) \ge 0$ everywhere with equality along $\gamma$.

## Depends on

- [Hopf–Rinow theorem](../../hopf-rinow-theorem/hopf-rinow.md)
- [Geodesics defined for all times](../../../../../metric-geometry/geodesics-in-metric-spaces/is-geodesic.md)

## Proof depends on

- [Hopf–Rinow theorem](../../hopf-rinow-theorem/hopf-rinow.md)

## Sources

- J. Cheeger and D. Gromoll, [*The splitting theorem for manifolds of nonnegative Ricci curvature*](https://doi.org/10.4310/jdg/1214430220), J. Differential Geom. 6 (1971), 119–128.
- P. Petersen, [*Riemannian Geometry*](https://doi.org/10.1007/978-3-319-26654-1), 3rd ed., Springer GTM 171, 2016, Ch. 7, §7.3, pp. 285–291.
