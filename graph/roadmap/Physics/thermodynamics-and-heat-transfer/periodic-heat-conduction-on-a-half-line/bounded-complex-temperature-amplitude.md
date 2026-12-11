# Bounded complex amplitude for periodic heat conduction

Let $k,\omega,A_0>0$. For a complex temperature field $h(x,t)=X(x)e^{i\omega t}$ in the half-line heat problem, the depth amplitude obeys

$$kX''=i\omega X,\qquad X(0)=A_0.$$

With $\beta=\sqrt{\omega/(2k)}$, the bounded solution on $x\ge0$ is

$$X(x)=A_0 e^{-(1+i)\beta x}.$$

## Depends on

- [Half-line heat problem with sinusoidal surface temperature](sinusoidal-surface-temperature.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../../Analysis/special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md): substitution of the time factor gives the equation for $X$.
- [Decaying exponential tends to zero](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/tendsto-exp-neg-mul.md): the modulus of the decaying depth factor tends to zero, while that of its reciprocal is unbounded.

## Expansion

Attach the two-exponential general solution for the complex depth equation and the modulus calculation used to discard the growing term in Lebl, §5.3.2, pp. 290–291.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §5.3.2, equation (5.12), p. 290, and the characteristic roots, general solution, boundedness and surface normalization on p. 291.
