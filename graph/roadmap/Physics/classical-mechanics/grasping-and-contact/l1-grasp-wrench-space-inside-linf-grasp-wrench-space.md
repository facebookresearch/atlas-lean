# Inclusion of the L1 grasp wrench space in the L∞ grasp wrench space

The grasp wrench space bounded by the total normal contact force lies inside the one bounded by the largest normal contact force, so its Ferrari–Canny quality is no larger.

Let $\mathcal{W}_{L_1}$ and $\mathcal{W}_{L_\infty}$ be the $L_1$- and $L_\infty$-bounded grasp wrench spaces of a $k$-contact grasp whose friction cones are all polyhedral (linearized), as on the [Ferrari–Canny grasp quality metric](ferrari-canny-grasp-quality-metric.md) page, and $Q$ the Ferrari–Canny quality.

**Theorem (Ferrari–Canny).** $\mathcal{W}_{L_1} \subseteq \mathcal{W}_{L_\infty}$, and consequently $Q(\mathcal{W}_{L_1}) \le Q(\mathcal{W}_{L_\infty})$.

**Proof.** Every contact force with $\sum_{i=1}^k f_{n,i} \le 1$ has $\max_i f_{n,i} \le 1$, so $\mathcal{W}_{L_1} \subseteq \mathcal{W}_{L_\infty}$; a ball inside $\mathcal{W}_{L_1}$ then lies inside $\mathcal{W}_{L_\infty}$.

## Depends on

- [Ferrari–Canny grasp quality metric](ferrari-canny-grasp-quality-metric.md)

## Proof depends on

- [Ferrari–Canny grasp quality metric](ferrari-canny-grasp-quality-metric.md)

## Sources

- C. Ferrari and J. Canny, *Planning Optimal Grasps*, Proceedings of the IEEE International Conference on Robotics and Automation (ICRA), 1992, 2290–2295, [doi:10.1109/robot.1992.219918](https://doi.org/10.1109/robot.1992.219918), p. 2292 (linearized friction cones) and pp. 2293–2294.
