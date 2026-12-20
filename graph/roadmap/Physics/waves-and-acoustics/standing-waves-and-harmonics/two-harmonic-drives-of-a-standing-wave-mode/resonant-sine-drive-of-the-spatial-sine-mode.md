# Resonant sine drive of the spatial sine mode

For $(x,t)\in\mathbb R^2$, consider the classical wave problem

$$u_{tt}-4u_{xx}=\sin(x)\sin(2t),\qquad u(x,0)=u_t(x,0)=0.$$

The solution is

$$u(x,t)=\sin(x)\left[\tfrac18\sin(2t)-\tfrac14t\cos(2t)\right].$$


## Depends on

- [Classical solution of the Cauchy problem for the wave equation on the line](../../../../Analysis/partial-differential-equations/wave-equation-on-the-line/classical-solution-of-the-wave-equation-on-the-line.md)
- [Partial derivative on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)

## Proof depends on

- [Duhamel's formula for the forced wave equation on the line](../../../../Analysis/partial-differential-equations/wave-equation-on-the-line/duhamel-s-formula-for-the-forced-wave-equation-on-the-line.md): the spatial change $y=x/2$ converts speed two to speed one.
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the spatial integration leaves $\tfrac12\sin x\int_0^t\sin(2(t-s))\sin(2s)\,ds$. The product equals $\tfrac12[\cos(2t-4s)-\cos(2t)]$; integrating the term independent of $s$ produces the time-weighted cosine.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=68), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.4.3, Example 2.4.3, (2.4.14)–(2.4.15), the reduced sine integral and its final evaluation, p. 58.
