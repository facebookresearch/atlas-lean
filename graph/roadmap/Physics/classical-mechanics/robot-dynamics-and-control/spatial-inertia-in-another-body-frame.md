# Spatial inertia in another body frame

Expressed in another body-fixed frame, the spatial inertia matrix of a rigid body is the congruence of its center-of-mass spatial inertia by the adjoint of the frame change, a generalization of Steiner's theorem.

Let a rigid body have [spatial inertia matrix](spatial-inertia-matrix-and-rigid-body-kinetic-energy.md) $\mathcal{G}_b$ in a center-of-mass frame $\{b\}$, and let $\{a\}$ be another body-fixed frame with constant transform $T_{ba} \in \mathrm{SE}(3)$, so that the body twists satisfy $\mathcal{V}_b = [\mathrm{Ad}_{T_{ba}}]\mathcal{V}_a$.

**Theorem (Lynch–Park, Equation (8.42)).** A symmetric matrix $\mathcal{G}_a$ satisfies $\frac{1}{2}\mathcal{V}_a^\top \mathcal{G}_a \mathcal{V}_a = \frac{1}{2}\mathcal{V}_b^\top \mathcal{G}_b \mathcal{V}_b$ for every twist $\mathcal{V}_a$ exactly when it is

$$
\mathcal{G}_a = [\mathrm{Ad}_{T_{ba}}]^\top \mathcal{G}_b [\mathrm{Ad}_{T_{ba}}].
$$

**Proof.** Substituting $\mathcal{V}_b = [\mathrm{Ad}_{T_{ba}}]\mathcal{V}_a$ gives $\frac{1}{2}\mathcal{V}_b^\top \mathcal{G}_b \mathcal{V}_b = \frac{1}{2}\mathcal{V}_a^\top [\mathrm{Ad}_{T_{ba}}]^\top \mathcal{G}_b [\mathrm{Ad}_{T_{ba}}] \mathcal{V}_a$ for every $\mathcal{V}_a$, and a symmetric matrix is determined by its quadratic form.

## Depends on

- [Spatial inertia matrix and rigid-body kinetic energy](spatial-inertia-matrix-and-rigid-body-kinetic-energy.md)
- [Homogeneous transformation matrices represent rigid motions](../robot-kinematics/homogeneous-transformation-matrices-represent-rigid-motions.md)

## Proof depends on

- [Spatial inertia matrix and rigid-body kinetic energy](spatial-inertia-matrix-and-rigid-body-kinetic-energy.md)

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 8.2.3, Equation (8.42).
