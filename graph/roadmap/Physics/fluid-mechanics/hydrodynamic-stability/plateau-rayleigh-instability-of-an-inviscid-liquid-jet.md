# Plateau–Rayleigh instability of an inviscid liquid jet

In the linearized theory, a cylindrical column of inviscid incompressible liquid held together by surface tension, at rest in the frame moving with the jet, with zero pressure outside and gravity neglected, has a growing axisymmetric normal mode, with profiles bounded at the axis, exactly when its wavelength exceeds the circumference of the column.

Let $\rho > 0$, $\gamma > 0$ and $R_0 > 0$. Use cylindrical coordinates $(r, \theta, z)$ in a frame moving with the jet, in which an inviscid incompressible liquid of density $\rho$ is at rest in the column $r < R_0$, with zero pressure outside, surface tension $\gamma$ on its surface and no gravity; surface tension balances its uniform pressure $P_0 = \gamma/R_0$. For a wavenumber $k > 0$ and $\omega \in \mathbb C$, an axisymmetric normal mode of wavenumber $k$ and frequency $\omega$ consists of a surface radius $R_0 + \tilde R\,e^{i(kz - \omega t)}$ with $\tilde R \neq 0$, a velocity $\big(u_r(r)\,e_r + u_z(r)\,e_z\big)e^{i(kz - \omega t)}$ and a pressure $P_0 + \tilde P(r)\,e^{i(kz - \omega t)}$, where $u_r$, $u_z$ and $\tilde P$ are complex-valued, continuously differentiable on $(0, R_0]$ and bounded near $r = 0$, and satisfy the linearized continuity and Euler equations

$$\frac{1}{r}\frac{d(ru_r)}{dr} + iku_z = 0, \qquad -i\omega\rho\,u_r = -\frac{d\tilde P}{dr}, \qquad -i\omega\rho\,u_z = -ik\tilde P \qquad (0 < r < R_0),$$

the linearized kinematic condition at the surface, $u_r(R_0) = -i\omega\tilde R$, and the linearized balance of pressure and surface tension at the surface,

$$\tilde P(R_0) = \frac{\gamma\tilde R}{R_0^2}\big(k^2R_0^2 - 1\big) .$$

Let $I_0$ and $I_1$ be the modified Bessel functions of the first kind of orders $0$ and $1$. Then:

1. If an axisymmetric normal mode of wavenumber $k$ and frequency $\omega \neq 0$ exists, then

    $$\omega^2 = \frac{\gamma k}{\rho R_0^2}\,\frac{I_1(kR_0)}{I_0(kR_0)}\,\big(k^2R_0^2 - 1\big) .$$

2. An axisymmetric normal mode of wavenumber $k$ with $\operatorname{Im}\omega > 0$, which grows exponentially in time, exists if and only if $kR_0 < 1$, that is, if and only if its wavelength $2\pi/k$ exceeds the circumference $2\pi R_0$ of the jet.

## Depends on

- [Modified Bessel function of the first kind of order zero](../../../Analysis/special-functions/elementary-transcendental-functions/modified-bessel-functions-of-the-first-kind/modified-bessel-i-zero.md)
- [Modified Bessel function of the first kind of order one](../../../Analysis/special-functions/elementary-transcendental-functions/modified-bessel-functions-of-the-first-kind/modified-bessel-i-one.md)

## Proof depends on

- [Derivatives of the modified Bessel functions of orders zero and one](../../../Analysis/special-functions/elementary-transcendental-functions/modified-bessel-functions-of-the-first-kind/derivatives-of-modified-bessel-i-zero-and-i-one.md)
- [Solutions of the modified Bessel equation of order one bounded at the origin](../../../Analysis/special-functions/elementary-transcendental-functions/modified-bessel-functions-of-the-first-kind/bounded-solutions-of-the-modified-bessel-equation-of-order-one.md)
- [Modulus of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md): $|e^{-i\omega t}| = e^{\operatorname{Im}\omega\, t}$, so a mode with $\operatorname{Im}\omega > 0$ grows exponentially.

## Remarks

The source's claims beyond the statement above. Short waves, with $kR_0$ large, behave like capillary waves on a flat surface, with $\omega$ of order $k^{3/2}$, since $I_1/I_0$ tends to $1$ (Section 5.2, p. 194). Reading the growth rate off a plot, the source finds the fastest-growing mode near $kR_0 \approx 0.7$, a wavelength of roughly $9R_0$, growing on a time scale of about $\sqrt{\rho R_0^3/\gamma}/0.34$ (pp. 194–195). For a jet falling under uniform gravity, the source models the flow as steady, inviscid and incompressible, of constant density, with a single axial speed across each cross-section, a constant nonzero volume flux and the surface pressure $\gamma/R$; Bernoulli's theorem then makes the radius $R$ shrink with the distance fallen, roughly like its inverse fourth root far down, and applying the cylinder's criterion at the local radius predicts a cutoff wavelength that shortens along the jet (Section 5.2.1, pp. 195–196).

## Sources

- D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, PDF version dated 10 June 2026, Section 5.2, on the Plateau-Rayleigh instability: the base state (5.12), the linearized equations (5.13), the kinematic condition (5.14), the pressure balance (5.15), the pressure profile (5.16), the dispersion relation that follows it and the displayed instability condition $kR_0 < 1$ (p. 194), pp. 191–195, and Section 5.2.1, "Gravity Makes the Flow Thinner", pp. 195–196; [lecture notes (PDF)](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf).
