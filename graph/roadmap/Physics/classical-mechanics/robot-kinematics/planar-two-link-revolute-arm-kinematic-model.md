# Planar two-link revolute arm kinematic model

A planar two-link revolute (RR) manipulator with unit link lengths $L_1 = L_2 = 1$ and relative joint angles $(\theta_1, \theta_2) \in \mathbb{R}^2$ maps joint angles $(\theta_1, \theta_2)$ to end-effector positions $p(\theta_1, \theta_2) \in \mathbb{R}^2$ inside the closed disk $\|p\|_2 \le 2$, with $2 \times 2$ position Jacobian $J(\theta_1, \theta_2)$.

Let the planar 2R serial arm have base at the origin, link lengths $L_1 = L_2 = 1$, shoulder angle $\theta_1 \in \mathbb{R}$ measured counterclockwise from the positive $x$-axis, and relative elbow angle $\theta_2 \in \mathbb{R}$ measured counterclockwise from link 1 to link 2. Its **forward kinematics map** $p : \mathbb{R}^2 \to \mathbb{R}^2$ is

$$
p(\theta_1, \theta_2) = \begin{bmatrix} \cos\theta_1 + \cos(\theta_1 + \theta_2) \\ \sin\theta_1 + \sin(\theta_1 + \theta_2) \end{bmatrix}.
$$

Its **end-effector position Jacobian** $J(\theta_1, \theta_2) \in \mathbb{R}^{2 \times 2}$ (with entries $\partial p_i / \partial \theta_j$) is

$$
J(\theta_1, \theta_2) = \begin{bmatrix} -\sin\theta_1 - \sin(\theta_1 + \theta_2) & -\sin(\theta_1 + \theta_2) \\ \cos\theta_1 + \cos(\theta_1 + \theta_2) & \cos(\theta_1 + \theta_2) \end{bmatrix},
$$

so that $\dot p = J(\theta_1, \theta_2)\dot\theta$ along every differentiable joint trajectory $\theta(t) = (\theta_1(t), \theta_2(t))$.

In $\mathrm{SE}(3)$ product-of-exponentials coordinates, this planar chain corresponds to $z$-axis revolute screws $\mathcal{S}_1 = (0, 0, 1, 0, 0, 0)$ and $\mathcal{S}_2 = (0, 0, 1, 0, -1, 0)$ with home pose $M = (I_3, (2, 0, 0))$.

## Depends on

- [The exponential of a screw motion and the product-of-exponentials formula](the-exponential-of-a-screw-motion-and-the-product-of-exponentials-formula.md)

## Proof depends on

- [The exponential of a screw motion and the product-of-exponentials formula](the-exponential-of-a-screw-motion-and-the-product-of-exponentials-formula.md)

## Background

- [Position of the second mass of the two-link pendulum](../rigid-bodies-and-mechanisms/constrained-two-link-pendulum/pos-2.md): related two-link planar geometry parameterized by absolute angles from the vertical axis.

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Chapter 4, Section 4.1.2 (planar open-chain examples, pp. 143–145) and Chapter 5, Section 5.1 (planar 2R Jacobian, pp. 171–174).
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 3, Section 3.3.1, A planar example, pp. 97–98.
- B. Siciliano, L. Sciavicco, L. Villani, and G. Oriolo, *Robotics: Modelling, Planning and Control*, Springer, 2009, [doi:10.1007/978-1-84628-642-1](https://doi.org/10.1007/978-1-84628-642-1), Chapter 2 (Kinematics) and Chapter 3 (Differential Kinematics), Two-link planar arm.
