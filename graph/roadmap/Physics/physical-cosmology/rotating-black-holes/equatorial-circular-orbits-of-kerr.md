# Equatorial circular orbits around a Kerr black hole

Circular timelike geodesics in the equatorial plane of a Kerr black hole sit at the roots of the radial potential of multiplicity at least two (three at the innermost stable circular orbit). They have explicit energy and angular velocity, and exist exactly outside the circular photon orbit.

Setting: the Kerr metric of [Kerr metric in Boyer–Lindquist coordinates](kerr-metric-boyer-lindquist.md) with $0 \le a < M$ (the case $a < 0$ follows by $\phi \mapsto -\phi$), the exterior $r > r_+$ of [horizons and extremality](kerr-horizons-and-extremality.md), and future-directed timelike geodesics in the equatorial plane $\theta = \pi/2$ with constant $r$. Upper signs refer to prograde orbits ($d\phi/dt > 0$, co-rotating with the hole), lower signs to retrograde ones. Put $\chi = a/M$. Write $\tilde E$ and $\tilde L$ for the energy and angular momentum per unit rest mass and $V_r$ for the radial potential of [the radial equation](radial-equation-for-equatorial-kerr-geodesics.md) with $\mu = 1$.

1. An equatorial timelike geodesic has constant $r$ exactly when $V_r(r) = 0$ and $V_r'(r) = 0$ at that radius.
2. Such an orbit has angular velocity $\Omega = d\phi/dt = \pm M^{1/2}/(r^{3/2} \pm a M^{1/2})$.
3. It exists iff $r^{3/2} - 3Mr^{1/2} \pm 2aM^{1/2} > 0$, that is, iff $r$ exceeds the circular photon orbit radius $r_{\mathrm{ph}} = 2M\big(1 + \cos(\tfrac23 \arccos(\mp\chi))\big)$. Its energy per unit rest mass is

    $$
    \tilde E = \frac{r^{3/2} - 2Mr^{1/2} \pm a M^{1/2}}{r^{3/4}\big(r^{3/2} - 3Mr^{1/2} \pm 2aM^{1/2}\big)^{1/2}} .
    $$

## Depends on

- [Kerr metric in Boyer–Lindquist coordinates](kerr-metric-boyer-lindquist.md)
- [Horizons and extremality of the Kerr metric](kerr-horizons-and-extremality.md)
- [Radial equation for equatorial Kerr geodesics](radial-equation-for-equatorial-kerr-geodesics.md)

## Proof depends on

- [Radial equation for equatorial Kerr geodesics](radial-equation-for-equatorial-kerr-geodesics.md)

## Sources

- J. M. Bardeen, W. H. Press and S. A. Teukolsky, "Rotating black holes: locally nonrotating frames, energy extraction, and scalar synchrotron radiation", The Astrophysical Journal 178 (1972), 347–369, §II, pp. 350–351: the conditions (2.11) for a circular orbit, the energy (2.12), the angular velocity (2.16), and the existence condition (2.17), whose root (2.18) is identified there as the circular photon orbit. https://doi.org/10.1086/151796 (scan: [NASA ADS](https://articles.adsabs.harvard.edu/pdf/1972ApJ...178..347B))
