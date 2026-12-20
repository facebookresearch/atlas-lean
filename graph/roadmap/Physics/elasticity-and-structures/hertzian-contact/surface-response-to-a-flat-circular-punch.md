# Surface response to a flat circular punch

Let $E^*>0$ be the effective modulus in the Boussinesq half-space model. For a radius $s>0$ and central pressure $c>0$, prescribe the normal pressure

$$
p_s(\rho)=\begin{cases}
c(1-\rho^2/s^2)^{-1/2},&0\le\rho<s,\\
0,&\rho\ge s.
\end{cases}
$$

Here $\rho$ denotes distance from the centre in the surface plane. At distance $r\ge 0$ from that centre the inward surface displacement is

$$
w_{p_s}(r)=\begin{cases}
\pi cs/E^*,&0\le r<s,\\
(2cs/E^*)\arcsin(s/r),&r\ge s.
\end{cases}
$$

The inverse sine takes values in $[-\pi/2,\pi/2]$. The pressure at the rim is assigned zero for integration.

## Depends on

- [Boussinesq normal surface displacement](boussinesq-normal-surface-displacement.md)

## Proof depends on

- [Nonnegative polar integration (real-pair form)](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/integration-in-planar-polar-coordinates/nonnegative-polar-integration-on-the-complex-plane.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Expansion

Use polar coordinates centred at the observation point. Inside the disc pair opposite rays and evaluate their combined chord integral. Outside, determine the angular aperture of the intersecting rays. Treat the rim separately, where one end of a chord can be the observation point, and justify the integrable inverse-square-root singularities at the ends.

## Sources

- V. L. Popov, M. Heß and E. Willert, [*Handbook of Contact Mechanics*](https://depositonce.tu-berlin.de/bitstreams/f8b48423-a130-4e72-b9e7-bd89b8d10233/download#page=330), Springer (2019), §11.1, pp. 320–322, (11.1)–(11.6) and (11.7)–(11.11), for the prescribed pressure, interior value and exterior value including the rim.
