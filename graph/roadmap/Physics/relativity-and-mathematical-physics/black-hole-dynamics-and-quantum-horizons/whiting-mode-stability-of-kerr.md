# Whiting's mode stability theorem for subextremal Kerr black holes

The Teukolsky equation governing scalar, electromagnetic and gravitational perturbations of a subextremal Kerr black hole admits no exponentially growing separated mode solutions that are ingoing at the future horizon and outgoing at infinity, despite superradiance.

Setting: signature $(-,+,+,+)$, units $G=c=1$. Consider the Kerr metric with mass $M$ and specific angular momentum $a$, $0\le|a|< M$, in Boyer–Lindquist coordinates $(t,r,\theta,\phi)$, with $\Delta=r^2-2Mr+a^2$, horizon radius $r_+=M+\sqrt{M^2-a^2}$, horizon angular velocity $\Omega_H=a/(r_+^2+a^2)$, and tortoise coordinate $r_\ast$ with $dr_\ast/dr=(r^2+a^2)/\Delta$. For spin weight $s\in\{0,\pm1,\pm2\}$, Teukolsky's master equation governs the corresponding Newman–Penrose scalar $\psi_s$ of a scalar, electromagnetic or linearized gravitational perturbation. A mode solution is a separated solution $\psi_s=e^{-i\omega t}e^{im\phi}S(\theta)R(r)$, $m\in\mathbb{Z}$, where $S$ is a smooth spin-weighted spheroidal harmonic with separation constant $\lambda$ and $R$ solves the radial Teukolsky equation

$$
\Delta^{-s}\frac{d}{dr}\left(\Delta^{s+1}\frac{dR}{dr}\right)+\left(\frac{K^2-2is(r-M)K}{\Delta}+4is\omega r-\lambda\right)R=0,\qquad K=(r^2+a^2)\omega-am,
$$

subject to the physical boundary conditions $R\sim\Delta^{-s}e^{-ikr_\ast}$ as $r\to r_+$, with $k=\omega-m\Omega_H$ (ingoing at the future event horizon), and $R\sim r^{-1-2s}e^{i\omega r_\ast}$ as $r\to\infty$ (outgoing at null infinity).

**Theorem (Whiting 1989).** For $0\le|a|< M$ and $s\in\{0,\pm1,\pm2\}$ there is no non-trivial mode solution of the Teukolsky equation with $\mathrm{Im}\,\omega>0$. Shlapentokh-Rothman (2015) extended the result for $s=0$ to real frequencies $\omega\neq 0$, with quantitative bounds on the radial resolvent.

## Depends on

- [Kerr metric in Boyer–Lindquist coordinates](../../physical-cosmology/rotating-black-holes/kerr-metric-boyer-lindquist.md)
- [Kerr horizons and extremality](../../physical-cosmology/rotating-black-holes/kerr-horizons-and-extremality.md)

## Proof depends on

- [Kerr ergoregion](../../physical-cosmology/rotating-black-holes/kerr-ergoregion.md)

## Expansion

(1) Introduce the Kinnersley tetrad and derive Teukolsky's master equation for spin weight $s$; (2) separate variables and study the spin-weighted spheroidal eigenvalue problem, including the properties of $\lambda$ for complex $\omega$; (3) define mode solutions and the boundary conditions at $r=r_+$ and $r=\infty$, and explain why, for $a\neq0$, the naive energy identity fails because the stationary Killing field is spacelike in the ergoregion (superradiance); (4) define Whiting's integral transformations of the radial and angular functions, which map a mode solution to a solution of a transformed equation whose boundary behaviour suffices for its energy identity; (5) prove that the transformed equation admits a conserved, positive-definite energy current, which forces $\mathrm{Im}\,\omega\le 0$; (6) record the quantitative real-frequency version and its use in the proof of decay on Kerr.

## Sources

- S. A. Teukolsky, Perturbations of a rotating black hole. I. Fundamental equations for gravitational, electromagnetic, and neutrino-field perturbations, The Astrophysical Journal 185 (1973), 635–647, doi:10.1086/152444.
- B. F. Whiting, Mode stability of the Kerr black hole, Journal of Mathematical Physics 30 (1989), 1301.
- Y. Shlapentokh-Rothman, Quantitative mode stability for the wave equation on the Kerr spacetime, Annales Henri Poincaré 16 (2015), no. 1, 289–345.
