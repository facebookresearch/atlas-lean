# Attenuation and phase lag of a periodic temperature field

Take the half-line heat equation with diffusivity $k>0$ and surface temperature $A_0\cos(\omega t)$, where $A_0,\omega>0$. Write $\beta=\sqrt{\omega/(2k)}$. The bounded steady response at the driving frequency is

$$u(x,t)=A_0e^{-\beta x}\cos(\omega t-\beta x),\qquad x\ge0.$$

At depth $x$ the temperature oscillation has amplitude $A_0e^{-\beta x}$ and lags the surface oscillation by a phase angle $\beta x$.

## Depends on

- [Half-line heat problem with sinusoidal surface temperature](sinusoidal-surface-temperature.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Bounded complex amplitude for periodic heat conduction](bounded-complex-temperature-amplitude.md): use the real part of the bounded depth amplitude multiplied by the time factor.
- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md): the scalar law factors the field into its real amplitude and $e^{i(\omega t-\beta x)}$.
- [Identities of planar rotation matrices](../../../LinearAlgebra/special-matrices/rotation-matrices/rotation-matrix-identities.md): rotation of a real amplitude through $\omega t-\beta x$ has real part equal to that amplitude times the cosine of the angle.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §5.3.2, equations (5.11)–(5.12), p. 290, and the real steady temperature, phase delay and oscillation amplitude on p. 291. See also §2.2.2, Theorem 2.2.2, p. 87, for Euler’s formula.
