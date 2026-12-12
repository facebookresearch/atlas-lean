# Resonant sine drive of the spatial sine mode

For $x\in\mathbb R$ and $-1<t<\infty$, consider the classical wave problem

$$u_{tt}-4u_{xx}=\sin(x)\sin(2t),\qquad u(x,0)=u_t(x,0)=0.$$

The solution is

$$u(x,t)=\sin(x)\left[\tfrac18\sin(2t)-\tfrac14t\cos(2t)\right].$$

The time-weighted cosine and the unweighted sine together give zero initial velocity. No damping or boundary conditions at finite spatial endpoints enter the problem.

## Depends on

- [Partial derivative on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)

## Proof depends on

- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md): the spatial integration leaves $\tfrac12\sin x\int_0^t\sin(2(t-s))\sin(2s)\,ds$. The product equals $\tfrac12[\cos(2t-4s)-\cos(2t)]$; integrating the term independent of $s$ produces the time-weighted cosine.

## Expansion

Attach the zero-data inhomogeneous d’Alembert formula (2.4.11) and its validity for both time directions (Remark 2.4.1(b), p. 56), in the oriented iterated-integral form (2.5.14), p. 65, used in Example 2.4.3.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=68), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.4.3, Example 2.4.3, (2.4.14)–(2.4.15), the reduced sine integral and its final evaluation, p. 58.
