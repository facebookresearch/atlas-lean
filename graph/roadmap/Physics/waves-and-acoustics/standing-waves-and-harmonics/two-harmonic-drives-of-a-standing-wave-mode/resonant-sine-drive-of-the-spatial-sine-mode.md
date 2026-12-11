# Resonant sine drive of the spatial sine mode

For $x\in\mathbb R$ and $-1<t<\infty$, consider the classical wave problem

$$u_{tt}-4u_{xx}=\sin(x)\sin(2t),\qquad u(x,0)=u_t(x,0)=0.$$

The solution is

$$u(x,t)=\sin(x)\left[\tfrac18\sin(2t)-\tfrac14t\cos(2t)\right].$$

The time-weighted cosine and the unweighted sine together give zero initial velocity. No damping or boundary conditions at finite spatial endpoints enter the problem.

## Depends on

- [Partial derivative on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)

## Proof depends on

- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md): the same spatial integration leaves $\tfrac12\sin(x)\int_0^t\sin(2(t-s))\sin(2s)\,ds$. One term after product-to-sum is independent of the integration variable, producing the factor $t$.
- [Product rule for partial derivatives](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): when the amplitude is differentiated, the derivative of $t\cos(2t)$ contains both $\cos(2t)$ and $-2t\sin(2t)$.
- [Variation of constants on a compact interval](../../../../Analysis/ordinary-differential-equations/variation-of-constants-on-a-compact-interval.md): independently, the sine-mode amplitude solves $v''+4v=\sin(2t)$ with both initial values zero. The displayed amplitude satisfies these equations. The constant-coefficient first-order system gives uniqueness within this mode (reverse time on the negative half of the interval).

## Expansion

Attach the inhomogeneous one-dimensional d’Alembert formula with zero initial data, §2.4.3 and §2.5.4, (2.5.14), p. 65, which gives the characteristic-triangle integral in the worked solution.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=68), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.4.3, Example 2.4.3, (2.4.14)–(2.4.15), the reduced sine integral and its final evaluation, p. 58.
