# The potential and circular velocity of a razor-thin axisymmetric disk through the Hankel transform

The potential of a razor-thin axisymmetric disk is a superposition, weighted by the zeroth-order Hankel transform of the surface density, of the potentials $-2\pi G\,e^{-k|z|}J_0(kR)$.

Let a disk in the plane $z = 0$ have a smooth axisymmetric surface density $\Sigma(R) \ge 0$, in cylindrical coordinates $(R, \varphi, z)$, and let

$$
S_0(k) = \int_0^\infty J_0(kR')\,R'\,\Sigma(R')\,\mathrm dR' \qquad (k > 0)
$$

be its zeroth-order Hankel transform, where $J_m$ is the [Bessel function of the first kind](../../../Analysis/special-functions/bessel-functions/bessel-j.md) of order $m$. Then, for surface densities for which the integrals below converge, a solution of the Poisson equation $\nabla^2\Phi = 4\pi G\,\Sigma(R)\,\delta(z)$ is

$$
\Phi(R, z) = -2\pi G\int_0^\infty e^{-k|z|}\,J_0(kR)\,S_0(k)\,\mathrm dk,
$$

and the circular velocity in the plane $z = 0$, $v_c^2(R) = R\,\partial\Phi/\partial R$ at $z = 0$, is

$$
v_c^2(R) = 2\pi G\,R\int_0^\infty J_1(kR)\,k\,S_0(k)\,\mathrm dk.
$$

## Depends on

- [Bessel function of the first kind](../../../Analysis/special-functions/bessel-functions/bessel-j.md)

## Proof depends on

- [Bessel’s differential equation](../../../Analysis/special-functions/bessel-functions/bessel-differential-equation.md)
- [Differentiation shifts the order of the first-kind Bessel series](../../../Analysis/special-functions/bessel-functions/two-order-shifts-of-the-complex-bessel-series.md)
- The Fourier–Bessel theorem $\int_0^\infty J_m(kR)\,J_m(k'R)\,R\,\mathrm dR = \delta(k - k')/k$ for $k, k' > 0$ (not yet a graph page)

## Expansion

- Prove that for each $k > 0$ the function $-2\pi G\,e^{-k|z|}J_0(kR)$ solves the razor-thin Poisson equation $R^{-1}\,\partial_R(R\,\partial_R\Phi) + \partial_z^2\Phi = 4\pi G\,\Sigma(R)\,\delta(z)$ for the surface density $k\,J_0(kR)$, using [Bessel’s differential equation](../../../Analysis/special-functions/bessel-functions/bessel-differential-equation.md) for $J_0$ (stated without proof in Bovy, 2026, §7.3.2, Equations (7.28)–(7.30)).
- Prove that $\Sigma(R) = \int_0^\infty J_0(kR)\,k\,S_0(k)\,\mathrm dk$, by the Fourier–Bessel theorem $\int_0^\infty J_m(kR)\,J_m(k'R)\,R\,\mathrm dR = \delta(k - k')/k$ for $k, k' > 0$ (stated without proof in Bovy, 2026, §7.3.2, Equations (7.31) and (7.32), with Appendix B, §B.3.5, Equation (B.50)).
- Prove that, by the linearity of the Poisson equation, the potential is the same superposition of the potentials $-2\pi G\,e^{-k|z|}J_0(kR)$, which is the potential of the statement (Bovy, 2026, §7.3.2, Equation (7.33)).
- Prove that $\mathrm dJ_0(x)/\mathrm dx = -J_1(x)$ ([Differentiation shifts the order of the first-kind Bessel series](../../../Analysis/special-functions/bessel-functions/two-order-shifts-of-the-complex-bessel-series.md)), so that differentiating the potential in $R$ at $z = 0$ gives the circular velocity of the statement (Bovy, 2026, §7.3.2, Equation (7.35), with Appendix B, §B.3.5, Equation (B.48)).

## Sources

- J. Bovy, *Dynamics and Astrophysics of Galaxies*, Princeton University Press, 2026, in its open online edition at <https://galaxiesbook.org>, Section 7.3.2 (potentials of razor-thin disks) and Appendix B, Section B.3.5 (Bessel functions).
- Online edition of Bovy (2026), pages for Section 7.3 and Appendix B.3 read 17 December 2026 (page SHA-256 8681643888ed8519a14616fe30345dd13d5eb7459d39704344b5cd2717538651 and c370784ba89787a66987379d6298285e85f0c939cf1b97f52f0e30f622606fd6); the step locators follow its section and equation numbers.
