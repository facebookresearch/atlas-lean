# Differential kinematics and null-space redundancy resolution

When a manipulator Jacobian $J \in \mathbb{R}^{m \times n}$ has full row rank ($m \le n$), the right Moore–Penrose pseudoinverse $J^\dagger = J^\top(JJ^\top)^{-1}$ gives the unique minimum-norm joint velocity achieving a desired task velocity $v$, and every other solution adds a vector in the orthogonal null-space projection $(I_n - J^\dagger J)\mathbb{R}^n$.

Let $J \in \mathbb{R}^{m \times n}$ have full row rank $m \le n$ (so $JJ^\top \in \mathbb{R}^{m \times m}$ is symmetric positive definite), and fix a desired task-space velocity $v \in \mathbb{R}^m$. Define the right pseudoinverse $J^\dagger = J^\top (J J^\top)^{-1} \in \mathbb{R}^{n \times m}$ and $P_N = I_n - J^\dagger J \in \mathbb{R}^{n \times n}$. Then:

1. **General solution set.** A joint velocity $\dot\theta \in \mathbb{R}^n$ satisfies $J\dot\theta = v$ if and only if there exists $\dot\theta_0 \in \mathbb{R}^n$ such that

    $$
    \dot\theta = J^\dagger v + P_N \dot\theta_0.
    $$

2. **Orthogonal null-space projector.** $P_N$ is symmetric ($P_N^\top = P_N$), idempotent ($P_N^2 = P_N$), satisfies $J P_N = 0$ and $(J^\dagger v)^\top (P_N \dot\theta_0) = 0$ for all $v \in \mathbb{R}^m$ and $\dot\theta_0 \in \mathbb{R}^n$, and projects orthogonally onto $\operatorname{range}(P_N) = \ker J$.
3. **Minimum Euclidean norm.** Among all solutions of $J\dot\theta = v$, $\dot\theta^\star = J^\dagger v$ uniquely minimizes $\|\dot\theta\|_2^2$, with

    $$
    \|J^\dagger v + P_N\dot\theta_0\|_2^2 = \|J^\dagger v\|_2^2 + \|P_N\dot\theta_0\|_2^2.
    $$

**Proof.** Since $J J^\dagger = I_m$, we have $J P_N = J - (J J^\dagger)J = 0$, so $\operatorname{range}(P_N) \subseteq \ker J$; conversely, if $u \in \ker J$ then $P_N u = u - J^\dagger J u = u$, proving $\operatorname{range}(P_N) = \ker J$. Every $\dot\theta = J^\dagger v + P_N \dot\theta_0$ therefore solves $J\dot\theta = v$, and conversely if $J\dot\theta = v$ then $\dot\theta = J^\dagger v + P_N\dot\theta$. Symmetry of $P_N$ follows from symmetry of $(JJ^\top)^{-1}$, and idempotence follows from $(J^\dagger J)^2 = J^\dagger (J J^\dagger) J = J^\dagger J$. Orthogonality holds because

$$
(J^\dagger v)^\top P_N \dot\theta_0 = v^\top (J J^\top)^{-1} J P_N \dot\theta_0 = 0.
$$

The Pythagorean identity then yields part 3, with equality if and only if $P_N\dot\theta_0 = 0$.

## Depends on

- [Pseudoinverse of a linear map](../../../LinearAlgebra/matrix-decompositions/generalized-inverses-and-least-squares/pseudoinverse/moore-penrose-pseudoinverse.md)
- [Body Jacobian and the space-body Jacobian relation](body-jacobian-and-space-body-relation.md)

## Proof depends on

- [Pseudoinverse of a linear map](../../../LinearAlgebra/matrix-decompositions/generalized-inverses-and-least-squares/pseudoinverse/moore-penrose-pseudoinverse.md)
- [Body Jacobian and the space-body Jacobian relation](body-jacobian-and-space-body-relation.md)

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 6.3, Inverse velocity kinematics, pp. 232–234.
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 3, Section 3.5.1, Redundant manipulators, pp. 129–132.
- B. Siciliano, L. Sciavicco, L. Villani, and G. Oriolo, *Robotics: Modelling, Planning and Control*, Springer, 2009, [doi:10.1007/978-1-84628-642-1](https://doi.org/10.1007/978-1-84628-642-1), Chapter 3 (Differential Kinematics and Statics), Redundant manipulators.
