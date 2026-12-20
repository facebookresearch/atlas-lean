# Coordinate derivatives for a momentum–position generator

Use new momentum $P$ and old position $q$ as independent coordinates on the transformation graph. Write the generating function in the form $S=S_2(P,q)-P\cdot Q$. Then

$$
Q_i=\frac{\partial S_2}{\partial P_i},\qquad
p_i=\frac{\partial S_2}{\partial q_i}\quad(1\le i\le n).
$$

Both signs are positive because $dS_2=Q\cdot dP+p\cdot dq$.

## Depends on

- [Generator of a change of phase coordinates](generator-of-a-change-of-phase-coordinates.md)
- [Coordinate Derivative](../../coordinate-derivative.md)

## Proof depends on

- [Partial derivative function of a differentiable function](../../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv-eq-fderiv-apply-of-differe.md)

## Expansion

Attach the product differential of $P\cdot Q$ in (8.64)–(8.65) used before equating the $dP$ and $dq$ coefficients, pp. 243–244.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=254), AMS GSM 140, author’s preliminary version, §8.4, pp. 243–244: (8.58) and (8.64) give $dS_2=Q\cdot dP+p\cdot dq$, and (8.66) gives both positive coefficient identities. The independent old position is $q$; the last term of (8.65) differentiates with respect to $Q$ and pairs with $dQ$, but should be $(\partial S_2/\partial q)\,dq$.
