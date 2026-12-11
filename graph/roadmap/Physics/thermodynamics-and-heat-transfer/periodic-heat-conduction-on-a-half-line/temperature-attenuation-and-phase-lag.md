# Attenuation and phase lag of a periodic temperature field

Take the half-line heat equation with diffusivity $k>0$ and surface temperature $A_0\cos(\omega t)$, where $A_0,\omega>0$. Write $\beta=\sqrt{\omega/(2k)}$. The bounded steady response at the driving frequency is

$$u(x,t)=A_0e^{-\beta x}\cos(\omega t-\beta x),\qquad x\ge0.$$

At depth $x$ the temperature oscillation has amplitude $A_0e^{-\beta x}$ and lags the surface oscillation by a phase angle $\beta x$.

## Depends on

- [Half-line heat problem with sinusoidal surface temperature](sinusoidal-surface-temperature.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)

## Proof depends on

- [Bounded complex amplitude for periodic heat conduction](bounded-complex-temperature-amplitude.md): use the real part of the bounded depth amplitude multiplied by the time factor.

## Expansion

Attach Euler’s formula for taking the real part of the separated complex exponential in Lebl, §5.3.2, p. 291 (§2.2.2, Theorem 2.2.2, p. 87).

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §5.3.2, equations (5.11)–(5.12), p. 290, and the real steady temperature, phase delay and oscillation amplitude on p. 291.
