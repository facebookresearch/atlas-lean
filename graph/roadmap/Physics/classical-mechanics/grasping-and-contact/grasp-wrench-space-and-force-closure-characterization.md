# Grasp wrench space and force-closure characterization

A multi-fingered grasp with grasp map $G \in \mathbb{R}^{d \times m_c}$ and convex friction cone $\mathcal{FC}$ achieves force closure ($G(\mathcal{FC}) = \mathbb{R}^d$) if and only if $G$ is surjective and there exists a strictly interior contact force $f_{c,0} \in \operatorname{int}(\mathcal{FC})$ satisfying $G f_{c,0} = 0$; for polyhedral friction cones this is equivalent to $0 \in \operatorname{int}(\mathcal{W}_{L_1})$.

Let $G \in \mathbb{R}^{d \times m_c}$ ($d \in \{3, 6\}$) be the grasp map of a $k$-contact grasp, let $\mathcal{FC} = \prod_{i=1}^k \mathcal{FC}_i$ in $\mathbb{R}^{m_c}$ be the closed convex product friction cone with nonempty interior $\operatorname{int}(\mathcal{FC})$, and assume each contact normal force satisfies $f_{n,i} \ge 0$ with $f_{c_i} = 0$ whenever $f_{n,i} = 0$. Define the **grasp wrench cone** $\mathcal{W}_c$ and **$L_1$-bounded grasp wrench space** $\mathcal{W}_{L_1}$ by

$$
\mathcal{W}_c = G(\mathcal{FC}) = \{G f_c : f_c \in \mathcal{FC}\}, \qquad \mathcal{W}_{L_1} = \left\{G f_c : f_c \in \mathcal{FC},\; \sum_{i=1}^k f_{n,i} \le 1\right\}.
$$

A grasp achieves **force closure** if $\mathcal{W}_c = \mathbb{R}^d$, meaning every external disturbance wrench $-\mathcal{F}_{\mathrm{ext}} \in \mathbb{R}^d$ can be balanced by some $f_c \in \mathcal{FC}$.

**Theorem.** Conditions 1 and 2 below are equivalent (Murray–Li–Sastry, Propositions 5.1–5.2). When every friction cone $\mathcal{FC}_i$ is polyhedral, they are also equivalent to condition 3 (Ferrari–Canny, p. 2292).

1. **Force closure.** $G(\mathcal{FC}) = \mathbb{R}^d$.
2. **Surjectivity plus strictly internal equilibrium force.** $\operatorname{rank} G = d$ and there exists $f_{c,0} \in \operatorname{int}(\mathcal{FC})$ such that $G f_{c,0} = 0$.
3. **Origin in the interior of the bounded grasp wrench space.** $0 \in \operatorname{int}(\mathcal{W}_{L_1})$ (polyhedral friction cones).

**Proof.** $(1 \Rightarrow 2)$: Since $G(\mathcal{FC}) = \mathbb{R}^d$, $G$ is surjective ($\operatorname{rank} G = d$). Pick any $f_1 \in \operatorname{int}(\mathcal{FC})$. By force closure ($G(\mathcal{FC}) = \mathbb{R}^d$), there exists $f_2 \in \mathcal{FC}$ with $G f_2 = -G f_1$. Since $\mathcal{FC}$ is a convex cone, $f_{c,0} = f_1 + f_2 \in \operatorname{int}(\mathcal{FC})$ and $G f_{c,0} = 0$. $(2 \Rightarrow 3)$: Let $f_{c,0} \in \operatorname{int}(\mathcal{FC})$ satisfy $G f_{c,0} = 0$ and rescale so $\sum_i f_{n,i,0} < 1$. Because $f_{c,0}$ lies in the open set $\{f_c \in \operatorname{int}(\mathcal{FC}) : \sum_i f_{n,i} < 1\}$ and $G : \mathbb{R}^{m_c} \to \mathbb{R}^d$ is a surjective linear map (hence an open map), $G$ maps a small ball around $f_{c,0}$ onto an open neighborhood of $0 = G f_{c,0}$ contained in $\mathcal{W}_{L_1}$, giving $0 \in \operatorname{int}(\mathcal{W}_{L_1})$. $(3 \Rightarrow 1)$: If $B_r(0) \subseteq \mathcal{W}_{L_1}$ for $r > 0$, then for any nonzero $w \in \mathbb{R}^d$, $\frac{r}{2\|w\|_2} w \in \mathcal{W}_{L_1} \subseteq G(\mathcal{FC})$; positive scaling by $\frac{2\|w\|_2}{r} > 0$ keeps the preimage in the cone $\mathcal{FC}$, proving $w \in G(\mathcal{FC})$.

## Depends on

- [Contact models, grasp map, and hand Jacobian](contact-models-grasp-map-and-hand-jacobian.md)

## Proof depends on

- [Contact models, grasp map, and hand Jacobian](contact-models-grasp-map-and-hand-jacobian.md)

## Background

- [Positive spanning sets and first-order form closure](positive-spanning-sets-and-first-order-form-closure.md): frictionless positive-spanning analogue of force closure.

## Sources

- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 5, Section 5.3, Propositions 5.1–5.3 (characterization of force-closure grasps), pp. 223–229.
- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 12.2.3 (force closure).
- C. Ferrari and J. Canny, *Planning Optimal Grasps*, Proceedings of the IEEE International Conference on Robotics and Automation (ICRA), 1992, 2290–2295, [doi:10.1109/robot.1992.219918](https://doi.org/10.1109/robot.1992.219918), p. 2292 (polyhedral friction cones).
