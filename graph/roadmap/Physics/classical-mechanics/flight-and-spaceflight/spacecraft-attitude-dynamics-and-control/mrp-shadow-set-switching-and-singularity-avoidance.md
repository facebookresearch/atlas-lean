# MRP shadow-set switching and global singularity avoidance

For every nonzero MRP vector $\sigma \in \mathbb{R}^3 \setminus \{0\}$, its shadow parameter $\sigma^s = -\sigma/\|\sigma\|^2$ represents the identical rotation in $\mathrm{SO}(3)$, satisfies the exact same kinematic ODE, and keeps $\|\sigma\| \le 1$ globally when switched on the unit sphere.

For any nonzero MRP vector $\sigma \in \mathbb{R}^3 \setminus \{0\}$, define the **shadow MRP vector** by spherical inversion through the unit sphere:

$$
\sigma^s = -\frac{\sigma}{\|\sigma\|^2}.
$$

**Theorem (Shadow MRP equivalence and singularity-free switching).**
1. **Antipodal quaternion and identical rotation.** If $\sigma$ corresponds to the unit quaternion $q = (q_0, q_v) \in S^3$ with $q_0 \notin \{-1, +1\}$, then $\sigma^s$ corresponds to the antipodal quaternion $-q = (-q_0, -q_v)$, and hence represents the exact same physical orientation $R(\sigma^s) = R(\sigma) \in \mathrm{SO}(3)$.
2. **Invariance of the kinematic differential equation.** Along any differentiable trajectory $\sigma(t) \in \mathbb{R}^3 \setminus \{0\}$ satisfying $\dot\sigma = \frac{1}{4} B(\sigma)\,\omega_B$, the shadow trajectory $\sigma^s(t) = -\sigma(t)/\|\sigma(t)\|^2$ obeys the identical differential equation

$$
\dot\sigma^s = \frac{1}{4} B(\sigma^s)\,\omega_B.
$$

3. **Global boundedness and singularity avoidance.** Under the switching map $\sigma \mapsto \sigma^s$ triggered whenever $\|\sigma\| > 1$ (or at $\|\sigma\| = 1$), the active MRP trajectory remains inside the closed unit ball $\{\sigma \in \mathbb{R}^3 : \|\sigma\| \le 1\}$ for all time, corresponding to principal rotation angles $|\phi| \le \pi$ and staying bounded away from the $|\phi| = 2\pi$ coordinate singularity.

**Proof.** For part 1, if $q = (q_0, q_v) \in S^3$ with $q_0 \neq \pm 1$, then $\|q_v\|^2 = 1 - q_0^2 = (1 - q_0)(1 + q_0) > 0$, so $\|\sigma\|^2 = \|q_v\|^2 / (1 + q_0)^2 = (1 - q_0)/(1 + q_0) > 0$. Therefore

$$
\sigma^s = -\frac{q_v / (1 + q_0)}{(1 - q_0)/(1 + q_0)} = \frac{-q_v}{1 + (-q_0)},
$$

which is the stereographic projection of $-q$. Since $R(-q) = R(q)$ on $\mathrm{SO}(3)$, $R(\sigma^s) = R(\sigma)$.

For part 2, since $-q$ satisfies the exact same linear right-product ODE $\frac{d}{dt}(-q) = \frac{1}{2}(-q)(0, \omega_B)$ and $-q_0 \neq -1$ (as $q_0 \neq 1$, equivalently $\sigma \neq 0$), applying the MRP kinematic differential equation theorem directly to $-q$ yields $\dot\sigma^s = \frac{1}{4} B(\sigma^s)\,\omega_B$. (Direct differentiation of $-\sigma/\|\sigma\|^2$ confirms the same identity algebraically.)

For part 3, $\|\sigma^s\| = 1/\|\sigma\|$, so $\|\sigma\| \ge 1$ implies $\|\sigma^s\| \le 1$, and $\|\sigma\| \le 1$ corresponds to $q_0 = (1 - \|\sigma\|^2)/(1 + \|\sigma\|^2) \ge 0$, i.e., $|\phi| \le \pi$, strictly excluding the singularity $q_0 = -1$.

## Depends on

- [Rot Matrix one eq rot Matrix neg one](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/rot-matrix-one-eq-rot-matrix-neg-one.md)
- [Modified Rodrigues parameters and stereographic projection from unit quaternions](modified-rodrigues-parameters-and-stereographic-projection.md)
- [Modified Rodrigues parameter kinematic differential equation](modified-rodrigues-parameter-kinematic-differential-equation.md)

## Proof depends on

- [Rot Matrix one eq rot Matrix neg one](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/rot-matrix-one-eq-rot-matrix-neg-one.md)
- [Modified Rodrigues parameters and stereographic projection from unit quaternions](modified-rodrigues-parameters-and-stereographic-projection.md)
- [Modified Rodrigues parameter kinematic differential equation](modified-rodrigues-parameter-kinematic-differential-equation.md)

## Sources

- H. Schaub and J. L. Junkins, *Stereographic orientation parameters for attitude dynamics: a generalization of the Rodrigues parameters*, Journal of the Astronautical Sciences 44(1) (1996), 1–19, Sections 2–3 (shadow MRP set and switching surface).
- H. Schaub and J. L. Junkins, *Analytical Mechanics of Space Systems*, 4th edition, AIAA, 2018, [doi:10.2514/4.105210](https://doi.org/10.2514/4.105210), Section 3.8.2 (Shadow MRP set).
