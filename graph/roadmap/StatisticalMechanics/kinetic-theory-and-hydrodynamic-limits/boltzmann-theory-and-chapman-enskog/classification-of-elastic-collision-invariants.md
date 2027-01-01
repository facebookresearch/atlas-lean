# Classification of elastic binary collision invariants

Every continuous function $\psi : \mathbb{R}^3 \to \mathbb{R}$ satisfying $\psi(v) + \psi(v_*) = \psi(v') + \psi(v'_*)$ for all elastic binary collisions is a linear combination $a + b \cdot v + c |v|^2$ of $1$, $v$ and $|v|^2$, and a measurable one satisfying it almost everywhere agrees almost everywhere with such a combination.

For velocities $v, v_* \in \mathbb{R}^3$ and unit scattering vector $\sigma \in \mathbb{S}^2$, recall the post-collisional velocities of an elastic binary collision:

$$
v' = \frac{v + v_*}{2} + \frac{|v - v_*|}{2}\,\sigma,
\qquad
v'_* = \frac{v + v_*}{2} - \frac{|v - v_*|}{2}\,\sigma.
$$

A function $\psi : \mathbb{R}^3 \to \mathbb{R}$ is a *collision invariant* if

$$
\psi(v) + \psi(v_*) = \psi(v') + \psi(v'_*)
$$

for all $v, v_* \in \mathbb{R}^3$ and $\sigma \in \mathbb{S}^2$ (or almost everywhere on $\mathbb{R}^3 \times \mathbb{R}^3 \times \mathbb{S}^2$ in the measurable version).

**Theorem (Boltzmann, 1872; Arkeryd, 1972; Cercignani, 1988).**

1. (Continuous case.) If $\psi : \mathbb{R}^3 \to \mathbb{R}$ is continuous and satisfies $\psi(v) + \psi(v_*) = \psi(v') + \psi(v'_*)$ for every $(v, v_*, \sigma)$, then there exist unique constants $a \in \mathbb{R}$, $b \in \mathbb{R}^3$, and $c \in \mathbb{R}$ such that

$$
\psi(v) = a + b \cdot v + c\, |v|^2
\qquad \text{for all } v \in \mathbb{R}^3.
$$

2. (Measurable case.) If $\psi : \mathbb{R}^3 \to \mathbb{R}$ is measurable and satisfies the collision-invariant equation for almost every $(v, v_*, \sigma)$, then $\psi$ agrees almost everywhere with $a + b \cdot v + c |v|^2$ for unique $a, c \in \mathbb{R}$ and $b \in \mathbb{R}^3$.

Physically, the five linearly independent collision invariants $(1, v_1, v_2, v_3, |v|^2)$ express conservation of mass, the three components of linear momentum, and kinetic energy. Continuity or measurability is essential: Hamel-basis additive functions $h : \mathbb{R}^3 \to \mathbb{R}$ satisfy $h(v) + h(v_*) = h(v') + h(v'_*)$ without being linear.

## Depends on

- [Elastic Boltzmann collision operator](../../../Physics/thermodynamics-and-heat-transfer/boltzmann-equation-and-the-h-theorem/elastic-boltzmann-collision-operator.md): elastic binary collision map $(v, v_*, \sigma) \mapsto (v', v'_*)$

## Proof depends on

- [Elastic Boltzmann collision operator](../../../Physics/thermodynamics-and-heat-transfer/boltzmann-equation-and-the-h-theorem/elastic-boltzmann-collision-operator.md): momentum and energy conservation of the collision sphere

## Background

- [Equality in the H-theorem forces a Maxwellian](../../../Physics/thermodynamics-and-heat-transfer/boltzmann-equation-and-the-h-theorem/maxwellians-and-equality-in-the-h-theorem.md): application identifying zero entropy-dissipation states as Maxwellians

## Sources

- C. Villani, "A review of mathematical topics in collisional kinetic theory", in *Handbook of Mathematical Fluid Dynamics*, Vol. I, North-Holland, 2002, Chapter 1, §2.3 (equation (43) and the statement after it), [doi:10.1016/S1874-5792(02)80004-0](https://doi.org/10.1016/S1874-5792(02)80004-0).
- C. Cercignani, *The Boltzmann Equation and Its Applications*, Applied Mathematical Sciences 67, Springer, 1988, Chapter II, §5, [doi:10.1007/978-1-4612-1039-9](https://doi.org/10.1007/978-1-4612-1039-9).
- L. Arkeryd, "On the Boltzmann equation. Part I: Existence", *Archive for Rational Mechanics and Analysis* 45 (1972), 1–16, Appendix, [doi:10.1007/BF00253392](https://doi.org/10.1007/BF00253392).
