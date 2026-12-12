# Yoshikawa manipulability ellipsoid and measure

For a manipulator Jacobian $J(\theta) \in \mathbb{R}^{m \times n}$ ($m \le n$) with singular values $\sigma_1 \ge \dots \ge \sigma_m \ge 0$, the unit joint-velocity ball maps to an ellipsoid with semi-axes $\sigma_i$, the dual force ellipsoid has semi-axes $\sigma_i^{-1}$, and the Yoshikawa measure $w(\theta) = \sqrt{\det(J J^\top)}$ equals $\prod_{i=1}^m \sigma_i$.

Let $J(\theta) \in \mathbb{R}^{m \times n}$ ($m \le n$) be a manipulator Jacobian with singular value decomposition $J(\theta) = U \Sigma V^\top$, left singular vectors $u_1, \dots, u_m \in \mathbb{R}^m$, and singular values $\sigma_1(\theta) \ge \dots \ge \sigma_m(\theta) \ge 0$. Define the **velocity manipulability ellipsoid** $\mathcal{E}_v(\theta)$ and **force manipulability ellipsoid** $\mathcal{E}_f(\theta)$ by

$$
\mathcal{E}_v(\theta) = \{ J(\theta)\dot\theta : \|\dot\theta\|_2 \le 1 \}, \qquad \mathcal{E}_f(\theta) = \{ f \in \mathbb{R}^m : \|J(\theta)^\top f\|_2 \le 1 \},
$$

the **Yoshikawa manipulability measure** $w(\theta) = \sqrt{\det(J(\theta)J(\theta)^\top)}$, and (when $\sigma_m(\theta) > 0$) the **condition number** $\kappa(J(\theta)) = \sigma_1(\theta)/\sigma_m(\theta)$ (calling $\theta$ **kinematically isotropic** when $\kappa(J(\theta)) = 1$). Then:

1. **Velocity ellipsoid semi-axes.** When $\sigma_m(\theta) > 0$ (full row rank $m$),

    $$
    \mathcal{E}_v(\theta) = \big\{ v \in \mathbb{R}^m : v^\top (J(\theta)J(\theta)^\top)^{-1} v \le 1 \big\} = \left\{ \sum_{i=1}^m c_i u_i : \sum_{i=1}^m \frac{c_i^2}{\sigma_i(\theta)^2} \le 1 \right\},
    $$

    with principal semi-axes along $u_1, \dots, u_m$ of lengths $\sigma_1(\theta), \dots, \sigma_m(\theta)$.

2. **Force ellipsoid duality.** When $\sigma_m(\theta) > 0$,

    $$
    \mathcal{E}_f(\theta) = \big\{ f \in \mathbb{R}^m : f^\top J(\theta)J(\theta)^\top f \le 1 \big\} = \left\{ \sum_{i=1}^m d_i u_i : \sum_{i=1}^m \sigma_i(\theta)^2 d_i^2 \le 1 \right\},
    $$

    with principal semi-axes along the same directions $u_1, \dots, u_m$ and reciprocal lengths $\sigma_1(\theta)^{-1}, \dots, \sigma_m(\theta)^{-1}$.

3. **Yoshikawa measure and isotropy.** For every $\theta \in \mathbb{R}^n$,

    $$
    w(\theta) = \sqrt{\det\big(J(\theta) J(\theta)^\top\big)} = \prod_{i=1}^m \sigma_i(\theta) \ge 0,
    $$

    reducing to $w(\theta) = |\det J(\theta)|$ when $m = n$. Moreover, $\kappa(J(\theta)) = 1$ holds if and only if $J(\theta)J(\theta)^\top = \sigma^2 I_m$ for some $\sigma > 0$.

**Proof.** Writing $J = U\Sigma V^\top$ gives $J J^\top = U D U^\top$ with $D = \operatorname{diag}(\sigma_1^2, \dots, \sigma_m^2)$. Under the orthogonal change of coordinates $c = U^\top v$ and $y = V^\top \dot\theta$, $v = J\dot\theta$ becomes $c_i = \sigma_i y_i$ ($1 \le i \le m$), so

$$
\sum_{i=1}^m \frac{c_i^2}{\sigma_i^2} = \sum_{i=1}^m y_i^2 \le \|y\|_2^2 = \|\dot\theta\|_2^2 \le 1
$$

(attaining equality with $y_j = 0$ for $j > m$), proving part 1. For part 2, $\|J^\top f\|_2^2 = f^\top J J^\top f = \sum_{i=1}^m \sigma_i^2 d_i^2$ where $d = U^\top f$. For part 3, $\det(J J^\top) = \det(U D U^\top) = \prod_{i=1}^m \sigma_i^2$, so taking the nonnegative square root gives $w(\theta) = \prod_{i=1}^m \sigma_i(\theta)$; finally $\sigma_1 = \sigma_m = \sigma > 0$ holds iff $D = \sigma^2 I_m$, i.e., $J J^\top = \sigma^2 I_m$.

## Depends on

- [Body Jacobian and the space-body Jacobian relation](body-jacobian-and-space-body-relation.md)
- [Statical duality between manipulator Jacobians and joint torques](statical-duality-of-jacobian-and-joint-torques.md)

## Proof depends on

- [Body Jacobian and the space-body Jacobian relation](body-jacobian-and-space-body-relation.md)
- [Statical duality between manipulator Jacobians and joint torques](statical-duality-of-jacobian-and-joint-torques.md)

## Sources

- T. Yoshikawa, *Manipulability of Robotic Mechanisms*, International Journal of Robotics Research 4(2) (1985), 3–9, [doi:10.1177/027836498500400201](https://doi.org/10.1177/027836498500400201), Section 2, Manipulability measure and ellipsoid, pp. 3–6.
- J. K. Salisbury and J. J. Craig, *Articulated Hands: Force Control and Kinematic Issues*, International Journal of Robotics Research 1(1) (1982), 4–17, [doi:10.1177/027836498200100102](https://doi.org/10.1177/027836498200100102), Section 4, Kinematic isotropy and condition number, pp. 11–14.
- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 5.4, Manipulability, pp. 196–199.
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 3, Section 3.4.4, Manipulability, pp. 127–129.
