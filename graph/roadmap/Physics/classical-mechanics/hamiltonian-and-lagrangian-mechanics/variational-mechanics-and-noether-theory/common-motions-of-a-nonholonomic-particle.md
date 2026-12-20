# When a constrained free particle also solves the action-multiplier equations

Let $f:\mathbb R\to\mathbb R$ be smooth. For a unit-mass particle $q=(x,y,z)$ with kinetic Lagrangian $L=|\dot q|^2/2$, impose the velocity constraint $\dot z=f(x)\dot y$. A $C^2$ curve $q$ on a connected time interval is an ideal mechanical trajectory when it satisfies the constraint and $\ddot q(t)=m(t)\,(0,-f(x(t)),1)$ for a continuous scalar function $m$. Such a trajectory has two constants $a,C$ and velocity

$$
 \dot x=a,\qquad \dot y=\frac{C}{\sqrt{1+f(x)^2}},\qquad \dot z=\frac{C f(x)}{\sqrt{1+f(x)^2}}.
$$

These formulas, integrated from the initial position, give the unique ideal motion for every compatible initial velocity. Among these motions, the ones that are also stationary for the augmented action with integrand $L-\lambda(t)(\dot z-f(x)\dot y)$ for some $C^1$ multiplier are **exactly the constant-velocity trajectories**. Equivalently, either $aC=0$ or $f$ is constant on the range of $x$ over the interval. Thus the criterion applies even when $f$ has a flat region but is not constant everywhere. Stationary means that the first variation of this action vanishes for every smooth variation of $x$, $y$, $z$ and $\lambda$ with compact support in the interior of the interval; it does not mean minimizing the action.

## Depends on

- [Partial derivative of the Lagrangian in velocity](../../../../Analysis/convex-analysis-and-variations/calculus-of-variations/euler-lagrange-equation/lagrangian-partial-v.md)
- [Partial derivative of the Lagrangian in position](../../../../Analysis/convex-analysis-and-variations/calculus-of-variations/euler-lagrange-equation/lagrangian-partial-x.md)
- [Pfaffian constraints and Lagrange–d'Alembert nonholonomic dynamics](../../robot-dynamics-and-control/pfaffian-constraints-and-lagrange-dalembert-nonholonomic-dynamics.md)
- [Variational extremum](../../../../Analysis/convex-analysis-and-variations/calculus-of-variations/euler-lagrange-equation/is-variational-extremum.md)

## Proof depends on

- [Pfaffian constraints and Lagrange–d'Alembert nonholonomic dynamics](../../robot-dynamics-and-control/pfaffian-constraints-and-lagrange-dalembert-nonholonomic-dynamics.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=334), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 10.5.A, printed pp. 323–324, especially the velocity constraints, augmented action and mechanical reaction equations (10..7)–(10..9), p. 324. The main result is derived here.

## Expansion

- Velocity integrals of the ideal motion under $\dot z=f(x)\dot y$: $\dot x$ and $\sqrt{1+f(x)^2}\,\dot y$ are constant along it.
- Euler–Lagrange equations of the augmented action with a velocity constraint and a $C^1$ multiplier, including the converse that they make the first variation vanish.
- The fundamental lemma of the calculus of variations for continuous functions.
