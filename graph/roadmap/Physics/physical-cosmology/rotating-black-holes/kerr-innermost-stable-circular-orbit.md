# Innermost stable circular orbit around a Kerr black hole

**Theorem (Bardeen, Press and Teukolsky).** For a Kerr black hole with $0 \le a < M$, equatorial circular geodesics are radially stable exactly when $r^2 - 6Mr \pm 8a\sqrt{Mr} - 3a^2 > 0$ and marginally stable when it vanishes, with the upper sign for prograde orbits. The innermost stable orbit decreases from $6M$ at $a = 0$ toward $M$ (prograde) and increases toward $9M$ (retrograde) as $a \to M$.

Setting: the Kerr metric of [Kerr metric in Boyer–Lindquist coordinates](kerr-metric-boyer-lindquist.md) with $0 \le a < M$ (the case $a < 0$ follows by $\phi \mapsto -\phi$), the exterior $r > r_+$ of [horizons and extremality](kerr-horizons-and-extremality.md), and future-directed timelike geodesics in the equatorial plane $\theta = \pi/2$ with constant $r$. Upper signs refer to prograde orbits ($d\phi/dt > 0$, co-rotating with the hole), lower signs to retrograde ones. Put $\chi = a/M$. These are the [equatorial circular orbits](equatorial-circular-orbits-of-kerr.md), of radius $r > r_{\mathrm{ph}}$, with energy $\tilde E$ per unit rest mass and radial potential $V_r$ of [the radial equation](radial-equation-for-equatorial-kerr-geodesics.md) with $\mu = 1$; stability against radial perturbations means $V_r''(r) < 0$ at the orbit's radius.

It is stable against radial perturbations iff $r^2 - 6Mr \pm 8a\sqrt{Mr} - 3a^2 > 0$, marginally stable iff this quantity is $0$, and unstable iff it is negative. The marginally stable radius, the inner boundary of the stable orbits (the innermost stable circular orbit), is

$$
r_{\mathrm{ms}} = M\Big(3 + Z_2 \mp \sqrt{(3 - Z_1)(3 + Z_1 + 2Z_2)}\Big),
$$

with $Z_1 = 1 + (1 - \chi^2)^{1/3}\big((1 + \chi)^{1/3} + (1 - \chi)^{1/3}\big)$ and $Z_2 = \sqrt{3\chi^2 + Z_1^2}$, and there $\tilde E = \sqrt{1 - 2M/(3 r_{\mathrm{ms}})}$. Equivalently, an orbit is stable iff $1 - \tilde E^2 > \tfrac23 M/r$, and the stable orbits are exactly those with $r > r_{\mathrm{ms}}$.

## Depends on

- [Equatorial circular orbits around a Kerr black hole](equatorial-circular-orbits-of-kerr.md)
- [Radial equation for equatorial Kerr geodesics](radial-equation-for-equatorial-kerr-geodesics.md)
- [Kerr metric in Boyer–Lindquist coordinates](kerr-metric-boyer-lindquist.md)
- [Horizons and extremality of the Kerr metric](kerr-horizons-and-extremality.md)

## Proof depends on

- [Equatorial circular orbits around a Kerr black hole](equatorial-circular-orbits-of-kerr.md)
- [Radial equation for equatorial Kerr geodesics](radial-equation-for-equatorial-kerr-geodesics.md)

## Remarks

Using $r_{\mathrm{ms}}$ as the inner edge of a thin accretion disk, and the resulting radiative efficiency, is an astrophysical model assumption, not part of the theorem.

Checks: at $\chi = 0$, $Z_1 = Z_2 = 3$ and both signs give $6M$; at $\chi = 1$, $Z_1 = 1$ and $Z_2 = 2$, giving $M(5 \mp 4)$.

## Sources

- J. M. Bardeen, W. H. Press and S. A. Teukolsky, "Rotating black holes: locally nonrotating frames, energy extraction, and scalar synchrotron radiation", The Astrophysical Journal 178 (1972), 347–369, §II, p. 351: the stability requirement on the second derivative of the radial potential, its three equivalent forms (2.20), and the marginally stable radius (2.21); the value of $\tilde E$ at $r_{\mathrm{ms}}$ is the first form taken with equality. https://doi.org/10.1086/151796 (scan: [NASA ADS](https://articles.adsabs.harvard.edu/pdf/1972ApJ...178..347B))
- M. Favata, "Conservative corrections to the innermost stable circular orbit (ISCO) of a Kerr black hole", Physical Review D 83 (2011), 024028; arXiv:1010.2553v2, §III, Eqs. (3.2)–(3.4): the ISCO radius in Boyer–Lindquist coordinates, the reduced energy of circular orbits, and the marginal-stability condition obtained from its radial derivative. https://doi.org/10.1103/PhysRevD.83.024028
- S. A. Teukolsky, "The Kerr metric", Classical and Quantum Gravity 32 (2015), 124006; arXiv:1410.2130v2. https://doi.org/10.1088/0264-9381/32/12/124006
