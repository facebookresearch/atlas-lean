# When a constrained free particle also solves the action-multiplier equations

Let $f:\mathbb R\to\mathbb R$ be smooth. For a unit-mass particle $q=(x,y,z)$ with kinetic Lagrangian $L=|\dot q|^2/2$, impose the velocity constraint $\dot z=f(x)\dot y$. On a connected time interval, a $C^2$ ideal mechanical trajectory has two constants $a,C$ and velocity

$$
 \dot x=a,\qquad \dot y=\frac{C}{\sqrt{1+f(x)^2}},\qquad \dot z=\frac{C f(x)}{\sqrt{1+f(x)^2}}.
$$

These formulas, integrated from the initial position, give the unique ideal motion for every compatible initial velocity. Among these motions, the ones that are also stationary for the augmented action with integrand $L-\lambda(t)(\dot z-f(x)\dot y)$ for some $C^1$ multiplier are **exactly the constant-velocity trajectories**. Equivalently, either $aC=0$ or $f$ is constant on the range of $x$ over the interval. Thus the criterion applies even when $f$ has a flat region but is not constant everywhere. Stationarity here uses fixed endpoint positions and free multiplier variations; it does not mean minimizing the action.

## Depends on

- [Partial derivative of the Lagrangian in velocity](../../../../Analysis/convex-analysis-and-variations/euler-lagrange-equation/lagrangian-partial-v.md): the momentum in an augmented-action equation is the derivative with respect to that velocity coordinate, holding position and multiplier fixed.
- [Partial derivative of the Lagrangian in position](../../../../Analysis/convex-analysis-and-variations/euler-lagrange-equation/lagrangian-partial-x.md): the derivative in position holds velocity fixed. The augmented term depends on the position $x$ through $f(x)$; the original kinetic energy does not.

## Proof depends on

- [Pfaffian constraints and Lagrange–d'Alembert nonholonomic dynamics](../../robot-dynamics-and-control/pfaffian-constraints-and-lagrange-dalembert-nonholonomic-dynamics.md): the constraint row is $(0,-f(x),1)$, never zero. The mass matrix is the identity and there is no applied force. The ideal acceleration is a scalar $m$ times this row; the sign of $m$ is a convention. Differentiate the velocity constraint and substitute $\ddot y=-fm$ and $\ddot z=m$ to get $(1+f^2)m=f^\prime(x)\dot x\dot y$. Therefore $\dot x=a$ is constant and the derivative of $\sqrt{1+f(x)^2}\,\dot y$ vanishes. This gives $C$ and the claimed velocities, hence uniqueness by integration. Conversely differentiating those velocities gives the stated constraint and ideal acceleration; their squared speed is $a^2+C^2$.
- [Euler–Lagrange equation](../../../../Analysis/convex-analysis-and-variations/euler-lagrange-equation/euler-lagrange-equation.md): vary each coordinate in the augmented action and vary $\lambda$ to get the constraint. Integration by parts gives $\ddot x=\lambda f^\prime(x)\dot y$, $\ddot y=-\dot\lambda f(x)-\lambda f^\prime(x)\dot x$, and $\ddot z=\dot\lambda$. Conversely these equations and the constraint annihilate the first variation. If $aC\ne0$ and $f$ changes along the path, there is an open time subinterval on which $f^\prime(x)\ne0$. The ideal motion there has $\dot y\ne0$ and $\ddot x=0$, so the first augmented equation forces $\lambda=0$ on that subinterval. Then $\ddot z=\dot\lambda=0$, contrary to the nonzero ideal multiplier $m=a f^\prime(x)\dot y/(1+f(x)^2)$. If $aC=0$ or $f$ is constant along the path, the velocity formulas are constant and $\lambda=0$ satisfies the augmented equations. Any admissible constant velocity has zero ideal acceleration and also satisfies the augmented equations with zero multiplier.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=334), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 10.5.A, printed pp. 323–324, especially the velocity constraints, augmented action and mechanical reaction equations (10..7)–(10..9), p. 324. Ivrii distinguishes the two equations and asks the reader to compare them. The solvable family, velocity integrals and classification of trajectories common to the two laws are deductions.
