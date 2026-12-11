# Positive-parameter profiles at a left beam end

For a positive spatial eigenvalue write $\lambda=k^4$, $k>0$. The possible profiles satisfying the condition at $x=0$ are the following two-parameter families:

- Clamped at $0$: $X(x)=A(\cosh(kx)-\cos(kx))+B(\sinh(kx)-\sin(kx))$.
- Free at $0$: $X(x)=A(\cosh(kx)+\cos(kx))+B(\sinh(kx)+\sin(kx))$.

In each case the right-end conditions remain to be imposed. For the separated displacement $u(x,t)=X(x)T(t)$, the time factor satisfies $T''+Kk^4T=0$.

## Depends on

- [Spatial modes with like beam ends](spatial-modes-with-like-beam-ends.md)
- [Mode Family](../beam-modes-simply-supported-mode-and-clamped-fre/mode-family.md)

## Proof depends on

- [Mode Family iterated Deriv four](../beam-modes-simply-supported-mode-and-clamped-fre/mode-family-iterated-deriv-four.md): each of the four characteristic functions satisfies the spatial mode equation.
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md): uniqueness for a prescribed four-component initial jet follows from the zero-initial-difference estimate for its first-order system.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)

## Expansion

Attach the spanning step in (4.2.44), p. 138: the four characteristic solutions have independent initial jets through order three and exhaust the fourth-order solution space.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=148), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.2.2, Example 4.2.8, (4.2.39)–(4.2.45), p. 138, and the free-end profile following (4.2.47), p. 139.
