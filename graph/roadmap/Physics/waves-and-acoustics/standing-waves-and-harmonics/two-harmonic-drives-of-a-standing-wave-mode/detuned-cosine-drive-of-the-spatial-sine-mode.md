# Detuned cosine drive of the spatial sine mode

For $x\in\mathbb R$ and $t\ge0$, consider the classical wave problem

$$u_{tt}-4u_{xx}=\sin(x)\cos(t),\qquad u(x,0)=u_t(x,0)=0.$$

The solution is

$$u(x,t)=\tfrac13\sin(x)\,[\cos(t)-\cos(2t)].$$

The second cosine is part of the response from rest; retaining only the drive frequency would not give the prescribed initial displacement.

## Depends on

- [Partial derivative on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)

## Proof depends on

- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md): integrating $\sin(\xi)$ from $x-2(t-s)$ to $x+2(t-s)$ reduces the source integral to $\tfrac12\sin(x)\int_0^t\sin(2(t-s))\cos(s)\,ds$. Product-to-sum integration gives the two cosine terms.
- [Variation of constants on a compact interval](../../../../Analysis/ordinary-differential-equations/variation-of-constants-on-a-compact-interval.md): independently substitute $u=\sin(x)v(t)$. The amplitude solves $v''+4v=\cos t$ with zero initial data; the displayed amplitude satisfies it, and initial-value uniqueness for the first-order pair $(v,v')$ fixes it among separated responses.

## Expansion

Attach the inhomogeneous one-dimensional d’Alembert formula with zero initial data, §2.4.3 and §2.5.4, (2.5.14), p. 65, which gives the characteristic-triangle integral in the worked solution.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=75), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.5.4, (2.5.14), Example 2.5.1 and Remark 2.5.4, p. 65.
