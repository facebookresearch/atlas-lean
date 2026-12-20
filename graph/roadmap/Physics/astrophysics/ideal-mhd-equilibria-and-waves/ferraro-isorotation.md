# Ferraro isorotation in a circular flow

Use cylindrical coordinates $(r,\phi,z)$ with unit vectors $e_r,e_\phi,e_z$ on a rotationally invariant open region of $\mathbb R^3$ away from the axis. In steady, axisymmetric ideal MHD, assume purely circular motion. Write $u$ for velocity and $B$ for magnetic induction:

$$
u=r\Omega e_\phi,\qquad B=B_p+B_\phi e_\phi,\qquad B_p=B_r e_r+B_z e_z,
$$

where the angular velocity $\Omega$ and field components are real $C^1$ functions of $(r,z)$. Assume $B$ is solenoidal. For the electric field impose perfect conduction $E=-u\times B$ and steady Faraday law $\nabla\times E=0$. No momentum balance is needed for this kinematic question.

**Theorem.** The poloidal derivative of the angular velocity vanishes:

$$
B_p\cdot\nabla\Omega=B_r\partial_r\Omega+B_z\partial_z\Omega=0.
$$

In particular, $\Omega(x(s))$ is constant on any interval on which a field line satisfies $x'(s)=B(x(s))$. The differential condition imposes no restriction at a point where $B_p=0$.

## Depends on

- [Ideal induction in the steady limit and perfect conduction](ideal-mhd-dynamics.md)

## Proof depends on

None.

## Sources

- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), J. Plasma Phys. 82 (2016), 205820301, pp. 12–13, (3.5), (3.8); §3.2.3, p. 17, (3.39)–(3.42). The electric formulation here is the stationary one.
- N. R. Schwartz, I. G. Abel, A. B. Hassam, M. Kelly and C. A. Romero-Talamás, [*MCTrans++: a 0-D model for centrifugal mirrors*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/mctrans-a-0d-model-for-centrifugal-mirrors/34337C5F6B7EF45C5ADDEAB78B0D8A7C), J. Plasma Phys. 90 (2024), 905900217, §2.1, pp. 3–4, (2.1), (2.3) and (2.5), for isorotation when $B_\phi=0$. Ogilvie allows a toroidal component too.
