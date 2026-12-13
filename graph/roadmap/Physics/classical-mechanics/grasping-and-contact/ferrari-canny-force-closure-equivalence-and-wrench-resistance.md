# Ferrari–Canny force-closure equivalence

For polyhedral friction cones, a grasp achieves force closure if and only if its Ferrari–Canny quality is strictly positive, $Q(\mathcal{W}_{L_1}) > 0$, equivalently $Q(\mathcal{W}_{L_\infty}) > 0$.

Let $\mathcal{W}_{L_1}$ and $\mathcal{W}_{L_\infty}$ be the compact convex $L_1$- and $L_\infty$-bounded grasp wrench spaces of a $k$-contact grasp ($k \ge 1$) whose friction cones $\mathcal{FC}_i$ are all polyhedral (linearized), in $\mathbb{R}^d$ ($d \in \{3, 6\}$) equipped with the scaled Euclidean norm $\|\cdot\|_\rho$.

The grasp achieves force closure if and only if $Q(\mathcal{W}_{L_1}) > 0$, if and only if $Q(\mathcal{W}_{L_\infty}) > 0$.

**Proof.** By the [inclusion of the $L_1$ grasp wrench space in the $L_\infty$ one](l1-grasp-wrench-space-inside-linf-grasp-wrench-space.md), $\mathcal{W}_{L_1} \subseteq \mathcal{W}_{L_\infty}$; conversely, $\max_i f_{n,i} \le 1$ implies $\sum_{i=1}^k f_{n,i} \le k$, so $\mathcal{W}_{L_\infty} \subseteq k\,\mathcal{W}_{L_1}$. Hence $0 \in \operatorname{int}(\mathcal{W}_{L_1})$ iff $0 \in \operatorname{int}(\mathcal{W}_{L_\infty})$, and the force-closure characterization for polyhedral friction cones gives the claim.

## Depends on

- [Ferrari–Canny grasp quality metric](ferrari-canny-grasp-quality-metric.md)
- [Grasp wrench space and force-closure characterization](grasp-wrench-space-and-force-closure-characterization.md)

## Proof depends on

- [Ferrari–Canny grasp quality metric](ferrari-canny-grasp-quality-metric.md)
- [Grasp wrench space and force-closure characterization](grasp-wrench-space-and-force-closure-characterization.md)
- [Inclusion of the L1 grasp wrench space in the L∞ grasp wrench space](l1-grasp-wrench-space-inside-linf-grasp-wrench-space.md)

## Sources

- C. Ferrari and J. Canny, *Planning Optimal Grasps*, Proceedings of the IEEE International Conference on Robotics and Automation (ICRA), 1992, 2290–2295, [doi:10.1109/robot.1992.219918](https://doi.org/10.1109/robot.1992.219918), p. 2292 (force closure for linearized friction cones) and pp. 2293–2294.
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 5, Section 5.3.2, Constructive force-closure conditions, pp. 224–229.
