# Radial equation for equatorial Kerr geodesics

Along a geodesic of the Kerr metric that stays in the equatorial plane, the energy and the axial angular momentum are constant, and the radial motion is governed by a single effective potential.

Setting: the [Kerr metric in Boyer–Lindquist coordinates](kerr-metric-boyer-lindquist.md) with mass $M > 0$ and rotation parameter $a$, with $\Delta = r^2 - 2Mr + a^2$. Let $\gamma$ be a geodesic in the region $\Delta > 0$ lying in the equatorial plane $\theta = \pi/2$, with four-momentum $p = \mu\, d\gamma/d\tau$ for a [freely falling test particle](../general-relativity-foundations/geodesic-motion-proper-time.md) of rest mass $\mu = 1$ (proper time $\tau$), or $p = d\gamma/d\lambda$ for an affinely parametrized null geodesic ($\mu = 0$). Write $\lambda = \tau/\mu$ in the first case.

1. The energy $E = -p_t$ and the axial angular momentum $L = p_\phi$ are constant along $\gamma$.
2. With $T = E(r^2 + a^2) - aL$ and

    $$
    V_r(r) = T^2 - \Delta\big[\mu^2 r^2 + (L - aE)^2\big],
    $$

    the radial coordinate satisfies $r^2\, dr/d\lambda = \pm \sqrt{V_r(r)}$ along $\gamma$; in particular $V_r \ge 0$ on it.

## Depends on

- [Kerr metric in Boyer–Lindquist coordinates](kerr-metric-boyer-lindquist.md)
- [Proper time and freely falling test particles](../general-relativity-foundations/geodesic-motion-proper-time.md)

## Proof depends on

- [Kerr metric in Boyer–Lindquist coordinates](kerr-metric-boyer-lindquist.md)
- [Proper time and freely falling test particles](../general-relativity-foundations/geodesic-motion-proper-time.md)

## Sources

- J. M. Bardeen, W. H. Press and S. A. Teukolsky, "Rotating black holes: locally nonrotating frames, energy extraction, and scalar synchrotron radiation", The Astrophysical Journal 178 (1972), 347–369, §II, p. 350: the constants of motion in Eq. (2.8), where the third constant $Q$ vanishes for motion that stays in the equatorial plane (the converse fails: at $a = 0$, radial infall at a fixed $\theta \ne \pi/2$ has $Q = 0$ too), and the radial equation (2.9a) with the potential $V_r$ of Eq. (2.10), at $\theta = \pi/2$ where $\Sigma = r^2$. https://doi.org/10.1086/151796 (scan: [NASA ADS](https://articles.adsabs.harvard.edu/pdf/1972ApJ...178..347B))
