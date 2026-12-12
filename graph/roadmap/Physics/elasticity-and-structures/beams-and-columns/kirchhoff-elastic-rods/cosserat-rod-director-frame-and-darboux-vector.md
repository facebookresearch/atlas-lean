# Cosserat director frame and Darboux strain vector of an inextensible rod

An inextensible, unshearable Kirchhoff elastic rod of length $L > 0$ is described by an arc-length-parametrized centerline $\mathbf{r} \colon [0, L] \to \mathbb{R}^3$ and a smooth right-handed orthonormal director frame $(\mathbf{d}_1, \mathbf{d}_2, \mathbf{d}_3)$ whose spatial rate of rotation defines the Darboux curvature-twist vector.

**Definition.** Let $L > 0$. An **inextensible unshearable rod configuration** on $[0, L]$ consists of a $C^2$ centerline curve $\mathbf{r} \colon [0, L] \to \mathbb{R}^3$ and a $C^1$ map $R \colon [0, L] \to \mathrm{SO}(3)$ with orthonormal columns $\mathbf{d}_1(s), \mathbf{d}_2(s), \mathbf{d}_3(s) \in \mathbb{R}^3$ satisfying $\mathbf{d}_1 \times \mathbf{d}_2 = \mathbf{d}_3$ and the inextensibility-unshearability constraint

$$
\mathbf{r}'(s) = \mathbf{d}_3(s) \qquad \text{for all } s \in [0, L].
$$

Because $R(s)^{\mathsf{T}} R(s) = I_3$, the matrix $R(s)^{\mathsf{T}} R'(s)$ is skew-symmetric for every $s \in [0, L]$; there is therefore a unique **Darboux strain vector**

$$
\mathbf{u}(s) = \kappa_1(s)\mathbf{d}_1(s) + \kappa_2(s)\mathbf{d}_2(s) + \tau(s)\mathbf{d}_3(s)
$$

satisfying $\mathbf{d}_i'(s) = \mathbf{u}(s) \times \mathbf{d}_i(s)$ for $i \in \{1, 2, 3\}$. Here $\kappa_1(s) = \mathbf{d}_2'(s)\cdot\mathbf{d}_3(s)$ and $\kappa_2(s) = \mathbf{d}_3'(s)\cdot\mathbf{d}_1(s)$ are the material bending curvatures (with centerline curvature $\kappa = \sqrt{\kappa_1^2 + \kappa_2^2} = |\mathbf{d}_3'|$), and $\tau(s) = \mathbf{d}_1'(s)\cdot\mathbf{d}_2(s)$ is the material twist rate.

## Depends on

- [Rodrigues' formula and exponential coordinates of rotations](../../../classical-mechanics/robot-kinematics/rodrigues-formula-and-exponential-coordinates-of-rotations.md)

## Proof depends on

None.

## Sources

- S. S. Antman, *Nonlinear Problems of Elasticity*, 2nd ed., Applied Mathematical Sciences Vol. 107 (Springer, 2005), Chapter 8, Section 8.1, [doi:10.1007/0-387-27649-1](https://doi.org/10.1007/0-387-27649-1).
- B. Audoly and Y. Pomeau, *Elasticity and Geometry: From Hair Curls to the Non-linear Response of Shells* (Oxford University Press, 2010), Chapter 3, Section 3.1, [ISBN 978-0-19-850625-6](https://global.oup.com/academic/product/elasticity-and-geometry-9780198506256).
