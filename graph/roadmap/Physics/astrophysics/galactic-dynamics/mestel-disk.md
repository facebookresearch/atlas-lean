# The Mestel disk has a flat rotation curve

The razor-thin axisymmetric disk with surface density $v_0^2/(2\pi G R)$ has potential $v_0^2 \ln(\sqrt{R^2 + z^2} + |z|)$ and a flat rotation curve $v_c = v_0$, with the same enclosed mass $v_0^2 R/G$ as the singular isothermal sphere of the same circular speed.

Let $G > 0$, $v_0 > 0$, and let the disk occupy the plane $z = 0$ with surface density $\Sigma(R) = v_0^2/(2\pi G R)$ in cylindrical coordinates $(R, \varphi, z)$. For every point $x = (R, \varphi, z)$ with $z \ne 0$ the Newtonian field

$$g(x) = -G\int_{\mathbb R^2} \Sigma(|y|)\, \frac{x - (y, 0)}{|x - (y, 0)|^3}\, dy$$

converges absolutely and equals $-\nabla\Phi(x)$ with

$$\Phi(R, z) = v_0^2 \ln\big(\sqrt{R^2 + z^2} + |z|\big).$$

Its radial component $-v_0^2 R/\big(\sqrt{R^2 + z^2}\,(\sqrt{R^2 + z^2} + |z|)\big)$ tends to $-v_0^2/R$ as $z \to 0$ for each $R > 0$, so the circular velocity in the plane is $v_c(R) = v_0$ for all $R > 0$, and the mass inside cylindrical radius $R$ is $M(<R) = 2\pi\int_0^R \Sigma(R')R'\, dR' = v_0^2 R/G$. The vertical field jumps by $4\pi G\Sigma(R)$ across the disk.

Thus the same flat rotation curve, and the same mass inside each radius, arise from a razor-thin disk and from a sphere: a rotation curve alone does not determine the shape of the mass distribution.

## Depends on

None.

## Proof depends on

- [The potential and circular velocity of a razor-thin axisymmetric disk through the Hankel transform](razor-thin-disk-potential.md)
- [Laplace transform and integral of a Bessel function of the first kind](../../../Analysis/special-functions/bessel-functions/laplace-transform-of-bessel-functions.md)
- [Bessel function of the first kind](../../../Analysis/special-functions/bessel-functions/bessel-j.md)

## Expansion

A good expansion adds three pages: (1) the potential of a razor-thin axisymmetric disk through the Hankel transform, $\Phi(R, z) = -2\pi G\int_0^\infty S_0(k)\, J_0(kR)\, e^{-k|z|}\, dk$ with $S_0(k) = \int_0^\infty \Sigma(R')J_0(kR')R'\, dR'$, valid when the field integral converges, up to an additive constant; (2) the Bessel integrals $\int_0^\infty J_m(x)\, dx = 1$ for $m \ge 0$ and $\int_0^\infty e^{-k|z|}J_0(kR)\, dk = 1/\sqrt{R^2 + z^2}$; (3) the convergence of the field integral for surface densities $O(1/R)$ at both ends, which makes the logarithmic potential meaningful only through its gradient. With these, $S_0(k) = v_0^2/(2\pi G k)$ and differentiating in $|z|$ identifies $\Phi$, as the source does.

- Prove that the zeroth-order Hankel transform of $\Sigma(R) = v_0^2/(2\pi G R)$ is $S_0(k) = v_0^2/(2\pi G k)$, by $\int_0^\infty J_0(x)\,dx = 1$ for the [Bessel function of the first kind](../../../Analysis/special-functions/bessel-functions/bessel-j.md) $J_0$ ([Laplace transform and integral of a Bessel function of the first kind](../../../Analysis/special-functions/bessel-functions/laplace-transform-of-bessel-functions.md)) (Bovy, 2026, §7.3.3.1, Equation (7.41)).
- Prove that $v_0^2\int_0^\infty e^{-k|z|}J_0(kR)\,dk = v_0^2/\sqrt{R^2 + z^2}$ ([Laplace transform and integral of a Bessel function of the first kind](../../../Analysis/special-functions/bessel-functions/laplace-transform-of-bessel-functions.md)), the derivative in $|z|$ of $v_0^2\ln\big(\sqrt{R^2 + z^2} + |z|\big)$ (stated without proof in Bovy, 2026, §7.3.3.1, the remark after Equation (7.42)).
- Prove that the circular velocity is $v_c^2(R) = v_0^2\,R\int_0^\infty J_1(kR)\,dk = v_0^2$, by $\int_0^\infty J_1(x)\,dx = 1$ ([Laplace transform and integral of a Bessel function of the first kind](../../../Analysis/special-functions/bessel-functions/laplace-transform-of-bessel-functions.md)) (stated without proof in Bovy, 2026, §7.3.3.1, Equation (7.43)).

## Sources

- J. Bovy, *Dynamics and Astrophysics of Galaxies*, open online textbook, [Section 7.3.3.1](https://galaxiesbook.org/chapters/II-01.-Gravitation-in-Galactic-Disks_3-Gravitational-potentials-from-disk-density-distributions.html) (the Mestel disk, with the razor-thin disk potential of Section 7.3.2).
- Online edition of Bovy (2026), pages for Section 7.3 and Appendix B.3 read 17 December 2026 (page SHA-256 8681643888ed8519a14616fe30345dd13d5eb7459d39704344b5cd2717538651 and c370784ba89787a66987379d6298285e85f0c939cf1b97f52f0e30f622606fd6); the step locators follow its section and equation numbers.
