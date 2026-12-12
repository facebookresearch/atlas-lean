# Pieper's kinematic decoupling for six-revolute spherical-wrist arms

If the last three revolute joint axes of a six-degree-of-freedom open chain intersect at a common wrist center, the six-dimensional inverse kinematics problem $T(\theta) = T_d$ decouples into a three-joint position problem for the wrist center followed by a three-joint orientation problem for the wrist.

Consider a 6R open chain with space-form forward kinematics

$$
T(\theta_1, \dots, \theta_6) = e^{[\mathcal{S}_1]\theta_1} e^{[\mathcal{S}_2]\theta_2} \cdots e^{[\mathcal{S}_6]\theta_6} M \in \mathrm{SE}(3)
$$

whose last three zero-pitch revolute axes $\mathcal{S}_4, \mathcal{S}_5, \mathcal{S}_6$ intersect at a common point $p_w \in \mathbb{R}^3$ in the home configuration $\theta = 0$, with $\omega_4 \times \omega_5 \ne 0$ and $\omega_5 \times \omega_6 \ne 0$. Fix a target pose $T_d = (R_d, p_d) \in \mathrm{SE}(3)$ and let $p_{w,e} = M^{-1} p_w \in \mathbb{R}^3$ be the wrist center in the end-effector frame. Then $(\theta_1, \dots, \theta_6)$ solves $T(\theta) = T_d$ if and only if:

1. **Position subproblem.** The first three joint angles satisfy the wrist-center equation

    $$
    e^{[\mathcal{S}_1]\theta_1} e^{[\mathcal{S}_2]\theta_2} e^{[\mathcal{S}_3]\theta_3} p_w = T_d p_{w,e}.
    $$

2. **Orientation subproblem.** Given any solution $(\theta_1, \theta_2, \theta_3)$ of part 1, the wrist joints $(\theta_4, \theta_5, \theta_6)$ satisfy the pure-rotation equation about $p_w$:

    $$
    e^{[\mathcal{S}_4]\theta_4} e^{[\mathcal{S}_5]\theta_5} e^{[\mathcal{S}_6]\theta_6} = \big(e^{[\mathcal{S}_1]\theta_1} e^{[\mathcal{S}_2]\theta_2} e^{[\mathcal{S}_3]\theta_3}\big)^{-1} T_d M^{-1},
    $$

    whose right-hand side fixes $p_w$ and reduces to an $\mathrm{SO}(3)$ Paden–Kahan Subproblem 2 + Subproblem 1 factorization. Away from the wrist singularity (where the displaced fourth and sixth axes become collinear), each reachable wrist-center solution yields at most two wrist-orientation branches.

**Proof.** Because $p_w$ lies on all three axes $\mathcal{S}_4, \mathcal{S}_5, \mathcal{S}_6$, each pure rotation $e^{[\mathcal{S}_j]\theta_j}$ ($j \in \{4, 5, 6\}$) fixes $p_w$. Applying $T(\theta) = T_d$ to $p_{w,e} = M^{-1}p_w$ gives part 1 independently of $(\theta_4, \theta_5, \theta_6)$. Conversely, once part 1 holds, the right-hand side $H \in \mathrm{SE}(3)$ of part 2 fixes $p_w$, so $H$ is a pure rotation about $p_w$. Applying both sides of part 2 to a point $q_6 \ne p_w$ on axis 6 (fixed by $e^{[\mathcal{S}_6]\theta_6}$) reduces $(\theta_4, \theta_5)$ to Paden–Kahan Subproblem 2: away from the wrist singularity where $H q_6 - p_w \parallel \omega_4$ (and since $\omega_5 \times \omega_6 \ne 0$ gives $q_6 - p_w \nparallel \omega_5$), Subproblem 2 yields at most two $(\theta_4, \theta_5)$ branches, and Subproblem 1 then determines $\theta_6$ uniquely from a point off axis 6.

## Depends on

- [The exponential of a screw motion and the product-of-exponentials formula](the-exponential-of-a-screw-motion-and-the-product-of-exponentials-formula.md)
- [Paden–Kahan subproblems for analytical inverse kinematics](paden-kahan-subproblems-for-analytical-inverse-kinematics.md)

## Proof depends on

- [The exponential of a screw motion and the product-of-exponentials formula](the-exponential-of-a-screw-motion-and-the-product-of-exponentials-formula.md)
- [Paden–Kahan subproblems for analytical inverse kinematics](paden-kahan-subproblems-for-analytical-inverse-kinematics.md)

## Sources

- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 3, Sections 3.3.3–3.3.4, Solving inverse kinematics using subproblems (spherical-wrist decoupling), pp. 104–114.
- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 6.1.1, Analytic inverse kinematics of 6R PUMA-type spherical-wrist arms, pp. 221–225.
- B. Siciliano, L. Sciavicco, L. Villani, and G. Oriolo, *Robotics: Modelling, Planning and Control*, Springer, 2009, [doi:10.1007/978-1-84628-642-1](https://doi.org/10.1007/978-1-84628-642-1), Chapter 2 (Kinematics), Kinematic decoupling and spherical wrist.
