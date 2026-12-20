# Detuned cosine drive of the spatial sine mode

For $(x,t)\in\mathbb R^2$, consider the classical wave problem

$$u_{tt}-4u_{xx}=\sin(x)\cos(t),\qquad u(x,0)=u_t(x,0)=0.$$

The solution is

$$u(x,t)=\tfrac13\sin(x)\,[\cos(t)-\cos(2t)].$$


## Depends on

- [Classical solution of the Cauchy problem for the wave equation on the line](../../../../Analysis/partial-differential-equations/wave-equation-on-the-line/classical-solution-of-the-wave-equation-on-the-line.md)
- [Partial derivative on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)

## Proof depends on

- [Duhamel's formula for the forced wave equation on the line](../../../../Analysis/partial-differential-equations/wave-equation-on-the-line/duhamel-s-formula-for-the-forced-wave-equation-on-the-line.md): the spatial change $y=x/2$ converts speed two to speed one.
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the spatial integration in (2.5.14) leaves $\tfrac12\sin x\int_0^t\sin(2(t-s))\cos s\,ds$. In this integral the product is $\tfrac12[\sin(2t-s)+\sin(2t-3s)]$, giving the stated difference of cosines.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=75), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.5.4, (2.5.14), Example 2.5.1 and Remark 2.5.4, p. 65.
