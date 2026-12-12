# Action multipliers need not give nonholonomic motion

Let $L(q,v,t)$ be a smooth Lagrangian in finite-dimensional coordinates, with ideal nonintegrable velocity constraints $a_j(q,t)\cdot\dot q=0$ given by independent smooth covectors. Ideal means that the reaction force does no work on virtual displacements $\delta q$ satisfying $a_j(q,t)\cdot\delta q=0$ for all $j$.

The mechanical equations for such a constrained motion have the form

$$L_q-\frac{d}{dt}L_v=\sum_j\mu_j(t)a_j(q,t),\qquad a_j(q,t)\cdot\dot q=0.$$

In general they are **not** the Euler–Lagrange equations obtained by varying $q$ and the multipliers in the action with integrand $L-\sum_j\lambda_j(t)a_j(q,t)\cdot\dot q$. The distinction concerns velocity constraints that cannot be integrated to position constraints, not ordinary multipliers for prescribed positions.

## Depends on

- [Smooth one-forms](../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/weinstein-conjecture/one-form.md): at fixed time each covector acts linearly on the velocity or the virtual displacement.
- [Partial derivative of the Lagrangian in velocity](../../../../Analysis/convex-analysis-and-variations/euler-lagrange-equation/lagrangian-partial-v.md): differentiate in velocity while holding position and time fixed; the total time derivative is then evaluated along the motion.
- [Partial derivative of the Lagrangian in position](../../../../Analysis/convex-analysis-and-variations/euler-lagrange-equation/lagrangian-partial-x.md): the position derivative instead keeps the velocity fixed.

## Proof depends on

- [Euler–Lagrange equation](../../../../Analysis/convex-analysis-and-variations/euler-lagrange-equation/euler-lagrange-equation.md): apply the fixed-endpoint Euler–Lagrange rule one coordinate at a time to the augmented action. Unlike the ideal reaction equation, it differentiates the constraint covectors along the curve as well as differentiating the multipliers.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=334), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 10.5.A, pp. 323–324, especially the velocity constraints, augmented action and mechanical equations (10..7)–(10..9), p. 324. The preceding (10..3)–(10..6) treat position constraints. The appendix asserts the distinction and invites the reader to work out the comparison; the coordinate calculation and example in the description are independent.
