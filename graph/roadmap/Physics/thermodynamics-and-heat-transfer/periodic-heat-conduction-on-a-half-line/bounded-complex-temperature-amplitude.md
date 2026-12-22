# Bounded complex amplitude for periodic heat conduction

Let $k,\omega,A_0>0$. For a complex temperature field $h(x,t)=X(x)e^{i\omega t}$ in the half-line heat problem, the depth amplitude obeys

$$kX''=i\omega X,\qquad X(0)=A_0.$$

With $\beta=\sqrt{\omega/(2k)}$, the bounded solution on $x\ge0$ is

$$X(x)=A_0 e^{-(1+i)\beta x}.$$

## Depends on

- [Half-line heat problem with sinusoidal surface temperature](sinusoidal-surface-temperature.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on


- [The complex exponential is holomorphic and equal to its own derivative](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): substitution of the time factor gives the equation for $X$.
- [Decaying exponential tends to zero](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/tendsto-exp-neg-mul.md): the modulus of the decaying depth factor tends to zero, while that of its reciprocal is unbounded.
- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md): the scalar case separates the real and imaginary exponents of each depth mode.
- [Identities of planar rotation matrices](../../../LinearAlgebra/special-matrices/rotation-matrices/rotation-matrix-identities.md): the factor $e^{\pm i\beta x}$ is a rotation and has modulus one.
- [Exponential solutions of the complex heat depth equation](complex-depth-exponential-solutions.md)

## Expansion

Establish the converse to the exponential-solutions lemma: every solution of $kX''=i\omega X$ on $(0,\infty)$ is a complex linear combination of the two characteristic exponentials in Lebl, §5.3.2, pp. 290–291. This requires the solution-space theorem for a second-order constant-coefficient linear equation allowing complex coefficients and distinct complex characteristic roots. For a solution continuous on $[0,\infty)$, extend the representation to $x=0$ by continuity.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §5.3.2, equation (5.12), p. 290, and the characteristic roots, general solution, boundedness and surface normalization on p. 291.
