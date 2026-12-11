# Positive-parameter profiles at a left beam end

Write a positive spatial parameter as $\lambda=k^4$ with $k>0$. The clamped and free profiles in Example 4.2.8 have the following forms:

- Clamped at $0$: $X(x)=A(\cosh(kx)-\cos(kx))+B(\sinh(kx)-\sin(kx))$.
- Two free ends: $X(x)=A(\cosh(kx)+\cos(kx))+B(\sinh(kx)+\sin(kx))$.

The right-end conditions restrict $A,B$ in an eigenmode. For the separated displacement $u(x,t)=X(x)T(t)$, the time factor satisfies $T''+Kk^4T=0$.

## Depends on

- [Spatial modes with like beam ends](spatial-modes-with-like-beam-ends.md)
- [Mode Family](../beam-modes-simply-supported-mode-and-clamped-fre/mode-family.md)

## Proof depends on

- [Mode Family iterated Deriv four](../beam-modes-simply-supported-mode-and-clamped-fre/mode-family-iterated-deriv-four.md): each of the four characteristic functions satisfies the spatial mode equation.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)

## Expansion

Attach the general-solution formula (4.2.44), p. 138, used before imposing the end conditions; Ivrii gives the family without a spanning proof.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=148), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.2.2, Example 4.2.8, (4.2.39)–(4.2.45), p. 138, and the free-end profile following (4.2.47), p. 139. Equation (4.2.45) implements the left clamp; p. 139 gives the displayed free profile for the beam with two free ends.
