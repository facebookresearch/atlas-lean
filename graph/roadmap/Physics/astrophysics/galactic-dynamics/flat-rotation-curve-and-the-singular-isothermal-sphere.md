# A spherical system has a flat rotation curve exactly when its density falls as the inverse square of radius

For a spherical mass distribution, the circular speed equals $v_0$ throughout $(0,R)$ if and only if the density equals $v_0^2/(4\pi G r^2)$ almost everywhere on $(0,R)$.

Let $G > 0$, $R \in (0, \infty]$ and $v_0 > 0$. Let $\rho : \mathbb R \to \mathbb R$ be a radial density, measurable and nonnegative on $[0, \infty)$ and bounded on every compact subinterval of $(0, \infty)$. Assume

$$\int_0^\infty \rho(s)\min(s^2,1)\,ds < \infty.$$

Write $M(<r) = 4\pi\int_0^r \rho(s)s^2\,ds$ for the enclosed mass. For the [Newtonian field](circular-velocity-of-a-spherical-mass-distribution.md) $g$ of this spherical distribution in $\mathbb R^3$, set $v_c(r) = \sqrt{r\,|g(r,0,0)|}$. Then the following are equivalent:

1. $v_c(r) = v_0$ for all $r \in (0, R)$;
2. $M(<r) = v_0^2\, r/G$ for all $r \in (0, R)$;
3. $\rho(r) = \dfrac{v_0^2}{4\pi G r^2}$ for Lebesgue-almost every $r \in (0, R)$.

Even when the rotation curve is not flat, spherical symmetry gives $M(<r) = v_c(r)^2 r/G$ for every $r \in (0,R)$.

If $R = \infty$ and condition 3 holds, the density has the singular isothermal sphere form $\rho(r) = \sigma^2/(2\pi G r^2)$ for almost every $r > 0$, with dispersion parameter $\sigma = v_0/\sqrt 2$. In this case $M(<r) \to \infty$ as $r \to \infty$.

## Expansion

Items 1 and 2 are equivalent by $v_c^2 = G M(<r)/r$. The function $M(<r)$ is absolutely continuous on $[0, r]$ with derivative $4\pi\rho(r)r^2$ almost everywhere, and $M(<r) \to 0$ as $r \to 0$; so 2 implies 3 by differentiation, and 3 implies 2 by integration from $0$. The integrability hypothesis holds for $v_0^2/(4\pi G r^2)$ on all of $(0, \infty)$.

## Sources

- [J. Bovy, *Dynamics and Astrophysics of Galaxies* (Princeton University Press, 2026, §§2.4.5 and 5.6.2)][bovy2026galaxies] (not read; unverified).

[bovy2026galaxies]: https://galaxiesbook.org/
