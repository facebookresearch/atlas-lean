# Ferrari–Canny grasp quality metric

The Ferrari–Canny grasp quality measure $Q(\mathcal{W})$ is the radius of the largest origin-centered Euclidean ball (in torque-scaled wrench coordinates) inscribed in the bounded grasp wrench space $\mathcal{W}_{L_1}$ or $\mathcal{W}_{L_\infty}$, quantifying the worst-case external disturbance wrench a grasp can resist per unit contact effort.

Fix a characteristic object length $\rho > 0$ so forces and moments share consistent units under the scaled Euclidean wrench norm $\|(f, m)\|_\rho = \sqrt{\|f\|_2^2 + \|m\|_2^2 / \rho^2}$ on $\mathbb{R}^d$ ($d \in \{3, 6\}$), and let $\overline{B}_r^\rho(0) = \{w \in \mathbb{R}^d : \|w\|_\rho \le r\}$. For a $k$-contact grasp with grasp map $G = [G_1, \dots, G_k]$ and friction cones $\mathcal{FC}_i$ ($i = 1, \dots, k$), let

$$
\mathcal{W}_i = \big\{ G_i f_{c_i} : f_{c_i} \in \mathcal{FC}_i,\; f_{n,i} \le 1 \big\} \subset \mathbb{R}^d
$$

denote the unit-normal-force wrench set of contact $i$.

1. **Sum-bounded ($L_1$) grasp wrench space.** Bounding the total normal force $\sum_{i=1}^k f_{n,i} \le 1$ defines the convex hull

    $$
    \mathcal{W}_{L_1} = \operatorname{conv}\!\left(\bigcup_{i=1}^k \mathcal{W}_i\right) = \left\{ \sum_{i=1}^k G_i f_{c_i} : f_{c_i} \in \mathcal{FC}_i,\; \sum_{i=1}^k f_{n,i} \le 1 \right\}.
    $$

2. **Individual-bounded ($L_\infty$) grasp wrench space.** Bounding each finger independently ($0 \le f_{n,i} \le 1$ for every $i$) defines the Minkowski sum

    $$
    \mathcal{W}_{L_\infty} = \mathcal{W}_1 \oplus \mathcal{W}_2 \oplus \dots \oplus \mathcal{W}_k = \left\{ \sum_{i=1}^k G_i f_{c_i} : f_{c_i} \in \mathcal{FC}_i,\; \max_{1 \le i \le k} f_{n,i} \le 1 \right\}.
    $$

3. **Ferrari–Canny epsilon quality metric.** For $\mathcal{W} \in \{\mathcal{W}_{L_1}, \mathcal{W}_{L_\infty}\}$, the **Ferrari–Canny grasp quality** is

    $$
    Q(\mathcal{W}) = \sup \big\{ r \ge 0 : \overline{B}_r^\rho(0) \subseteq \mathcal{W} \big\},
    $$

    with the convention $Q(\mathcal{W}) = 0$ whenever $0 \notin \operatorname{int}(\mathcal{W})$.

## Depends on

- [Grasp wrench space and force-closure characterization](grasp-wrench-space-and-force-closure-characterization.md)

## Proof depends on

- [Grasp wrench space and force-closure characterization](grasp-wrench-space-and-force-closure-characterization.md)

## Sources

- C. Ferrari and J. Canny, *Planning Optimal Grasps*, Proceedings of the IEEE International Conference on Robotics and Automation (ICRA), 1992, 2290–2295, [doi:10.1109/robot.1992.219918](https://doi.org/10.1109/robot.1992.219918), $L_1$ and $L_\infty$ grasp wrench spaces and largest-ball quality metric.
