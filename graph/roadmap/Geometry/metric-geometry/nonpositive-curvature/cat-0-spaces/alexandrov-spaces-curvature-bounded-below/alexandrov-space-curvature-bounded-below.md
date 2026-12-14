# Alexandrov space of curvature bounded below

An Alexandrov space of curvature at least $\kappa \in \mathbb{R}$ is a complete, locally compact, finite-dimensional length space in which every point has a neighborhood satisfying the four-point Alexandrov comparison condition for curvature $\kappa$ (and having diameter at most $\pi/\sqrt{\kappa}$ in dimension one when $\kappa > 0$).

Fix a real number $\kappa \in \mathbb{R}$. A metric space $(X, d)$ is an **Alexandrov space of curvature $\ge \kappa$** (written $\mathrm{CBB}(\kappa)$) if:

**Metric hypotheses.** $(X, d)$ is a complete, locally compact length space of finite Hausdorff dimension $n < \infty$.

**Local four-point comparison.** Every point $p \in X$ has an open neighborhood $U$ such that every quadruple $(x; y_1, y_2, y_3)$ in $U$ satisfies the four-point curvature comparison condition $\operatorname{Alex}(\kappa)$: the sum of the three comparison angles in the $2$-dimensional model space $M_\kappa^2$ at $x$ satisfies

$$\tilde\angle_\kappa(y_1, x, y_2) + \tilde\angle_\kappa(y_2, x, y_3) + \tilde\angle_\kappa(y_3, x, y_1) \le 2\pi$$

whenever all three model triangles are admissible (for $\kappa > 0$, perimeter $< 2\pi/\sqrt{\kappa}$).

**One-dimensional diameter condition.** When $\kappa > 0$ and $\dim_H(X) = 1$, require $\operatorname{diam}(X) \le \pi/\sqrt{\kappa}$ (i.e., $X$ is a segment of length at most $\pi/\sqrt{\kappa}$ or a circle of length at most $2\pi/\sqrt{\kappa}$).

Equivalently, in every sufficiently small neighborhood $U$, geodesic triangles are at least as fat as their comparison triangles in $M_\kappa^2$. Every complete smooth Riemannian manifold of dimension $n \ge 2$ with sectional curvature $K \ge \kappa$ is a $\mathrm{CBB}(\kappa)$ Alexandrov space.

## Depends on

- [Length space](../../../geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/is-length-space.md)
- [Is Alex](../../../../discrete-geometry/part-02/four-point-comparison-for-curvature-bounded-belo/is-alex.md)
- [Four Point Comparison](../../../../discrete-geometry/part-02/four-point-comparison-for-curvature-bounded-belo/four-point-comparison.md)

## Proof depends on

- [Is Alex](../../../../discrete-geometry/part-02/four-point-comparison-for-curvature-bounded-belo/is-alex.md)
- [Metric Hopf–Rinow (Cohn–Vossen) theorem](../../../pointed-gromov-hausdorff-convergence/gromov-hausdorff-theory/metric-hopf-rinow-cohn-vossen.md)

## Sources

- D. Burago, Yu. Burago, and S. Ivanov, [*A Course in Metric Geometry*](https://doi.org/10.1090/gsm/033), AMS GSM 33, 2001, Ch. 10, §§10.1–10.2, Definition 10.1.1, pp. 347–355.
- S. Alexander, V. Kapovitch, and A. Petrunin, [*Alexandrov Geometry: Foundations*](https://doi.org/10.1090/gsm/236), AMS GSM 236, 2024, Ch. 8.
