# The Jeans equations for the density and the mean velocity

Integrating the collisionless Boltzmann equation over velocities, against $1$ and against a velocity component, gives the continuity equation for the density and an equation of motion for the mean velocity.

Let $f(\vec x, \vec v, t) \ge 0$ be a continuously differentiable solution of the [collisionless Boltzmann equation](collisionless-boltzmann-equation.md) $\partial f/\partial t + \vec v\cdot\partial f/\partial \vec x - \partial\Phi/\partial\vec x\cdot\partial f/\partial\vec v = 0$ in a potential $\Phi(\vec x, t)$, decaying in $\vec v$ fast enough that its velocity moments up to second order converge and may be differentiated under the integral sign, and that the boundary terms at $|\vec v| \to \infty$ in the integrations below vanish. Where the density $\nu = \int f\,\mathrm d\vec v$ is positive, let

$$
\bar v_i = \frac{1}{\nu}\int v_i\,f\,\mathrm d\vec v, \qquad \sigma^2_{ij} = \frac{1}{\nu}\int (v_i - \bar v_i)(v_j - \bar v_j)\,f\,\mathrm d\vec v
$$

be the mean velocity and the velocity dispersion tensor. Then, with summation over the repeated index $i$,

$$
\frac{\partial \nu}{\partial t} + \nabla\cdot(\nu\,\bar{\vec v}) = 0, \qquad \nu\,\frac{\partial \bar v_j}{\partial t} + \nu\,\bar v_i\,\frac{\partial \bar v_j}{\partial x_i} + \nu\,\frac{\partial \Phi}{\partial x_j} + \frac{\partial (\nu\,\sigma^2_{ij})}{\partial x_i} = 0 \quad (j = 1, 2, 3).
$$

## Depends on

- [The collisionless Boltzmann equation](collisionless-boltzmann-equation.md)

## Proof depends on

- The divergence theorem (not yet a graph page)

## Expansion

- Prove that integrating the collisionless Boltzmann equation over $\vec v$ gives the continuity equation: the term with $\partial f/\partial\vec v$ vanishes by the divergence theorem in velocity space because $f$ goes to zero as $|\vec v| \to \infty$, and the derivatives in the other two terms can be taken outside the integral (Bovy, 2026, §5.4.1, Equations (5.38) and (5.39)).
- Prove that multiplying the collisionless Boltzmann equation by $v_j$, integrating over $\vec v$, and subtracting $\bar v_j$ times the continuity equation gives the second equation of the statement (stated without proof in Bovy, 2026, §5.4.1, Equation (5.40)).

## Sources

- J. Bovy, *Dynamics and Astrophysics of Galaxies*, Princeton University Press, 2026, in its open online edition at <https://galaxiesbook.org>, Section 5.4.1 (the Jeans equations for the density and the mean velocity).
- Online edition of Bovy (2026), page for Section 5.4 read 17 December 2026 (page SHA-256 9d70eb541d699582137348025ce8424057ec0528dc11d276d75452c182e7c5b4); the step locators follow its section and equation numbers.
