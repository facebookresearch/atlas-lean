# Action multipliers need not give nonholonomic motion

Let $L(q,v,t)$ be a smooth Lagrangian in finite-dimensional coordinates, with velocity constraints $a_j(q,t)\cdot\dot q=0$ given by pointwise linearly independent smooth covectors. The constraints are nonintegrable when they cannot be rewritten as position constraints $f_j(q,t)=0$.

The mechanical equations for such a constrained motion have the form

$$L_q-\frac{d}{dt}L_v=\sum_j\mu_j(t)a_j(q,t),\qquad a_j(q,t)\cdot\dot q=0,$$

with unknown multipliers $\mu_j(t)$. Their reaction term $\sum_j\mu_j a_j$ does no work on virtual displacements $\delta q$ satisfying $a_j(q,t)\cdot\delta q=0$ for all $j$.

The augmented action has integrand $L-\sum_j\lambda_j(t)a_j(q,t)\cdot\dot q$, and its Euler–Lagrange equations come from varying $q$ and the multipliers $\lambda_j$. For some $L$ and some nonintegrable covectors $a_j$ as above, there is a curve $q$ that, with some multipliers $\lambda_j$, satisfies the Euler–Lagrange equations of the augmented action and the constraints, yet satisfies the mechanical equations for no choice of $\mu_j$. The distinction concerns velocity constraints that cannot be integrated to position constraints, not ordinary multipliers for prescribed positions.

## Depends on

- [Smooth one-forms](../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/weinstein-conjecture/one-form.md): at fixed time each covector acts linearly on the velocity or the virtual displacement.
- [Partial derivative of the Lagrangian in velocity](../../../../Analysis/convex-analysis-and-variations/calculus-of-variations/euler-lagrange-equation/lagrangian-partial-v.md): differentiate in velocity while holding position and time fixed; the total time derivative is then evaluated along the motion.
- [Partial derivative of the Lagrangian in position](../../../../Analysis/convex-analysis-and-variations/calculus-of-variations/euler-lagrange-equation/lagrangian-partial-x.md): the position derivative instead keeps the velocity fixed.

## Proof depends on

- [Euler–Lagrange equation](../../../../Analysis/convex-analysis-and-variations/calculus-of-variations/euler-lagrange-equation/euler-lagrange-equation.md): apply the fixed-endpoint Euler–Lagrange rule one coordinate at a time to the augmented action. Unlike the mechanical equations, it differentiates the constraint covectors along the curve as well as differentiating the multipliers.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=334), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 10.5.A, pp. 323–324, especially the velocity constraints, augmented action and mechanical equations (10..7)–(10..9), p. 324. The preceding (10..3)–(10..6) treat position constraints. The mechanical equations are the source's (10..9); the remark that their reaction term does no work on virtual displacements is a gloss added here. The appendix asserts the distinction and invites the reader to work out the comparison.
