# Squire modes of a viscous parallel shear flow decay

A normal-mode disturbance of a viscous parallel shear flow that carries vertical vorticity, vanishing at both walls, but no vertical velocity always decays: its decay rate is the viscosity times a ratio of integrals that is positive for every nonzero vorticity profile vanishing at the walls.

Let $h > 0$ and $\nu > 0$, let $U \in C([-h, h])$ be real-valued, the profile of a parallel base flow $u = U(z)\,e_x$ in the channel $-h \le z \le h$, let $k_x > 0$ and $k_y \ge 0$ with $k^2 = k_x^2 + k_y^2$, and let $\omega \in \mathbb C$. Suppose that $\zeta \in C^2([-h, h]; \mathbb C)$ is not identically zero and solves the homogeneous Squire equation with zero wall-normal vorticity at both walls,

$$i\big(k_xU(z) - \omega\big)\zeta(z) - \nu\big(\zeta''(z) - k^2\zeta(z)\big) = 0 \quad (-h \le z \le h), \qquad \zeta(-h) = \zeta(h) = 0 .$$

Then

$$\operatorname{Im}\omega = -\nu\,\frac{\displaystyle\int_{-h}^{h}\big(|\zeta'(z)|^2 + k^2|\zeta(z)|^2\big)\,dz}{\displaystyle\int_{-h}^{h}|\zeta(z)|^2\,dz} < 0,$$

so the vorticity disturbance $\zeta(z)\,e^{i(k_xx + k_yy - \omega t)}$ decays exponentially in time.

## Depends on

- [Orr–Sommerfeld and Squire equations](orr-sommerfeld-and-squire-equations.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Modulus of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md): $|e^{-i\omega t}| = e^{\operatorname{Im}\omega\, t}$, so $\operatorname{Im}\omega < 0$ gives exponential decay.

## Remarks

The source's claims beyond the statement above. The equation is the Squire equation of [Orr–Sommerfeld and Squire equations](orr-sommerfeld-and-squire-equations.md) with zero vertical velocity; the source calls its nonzero solutions that vanish at both walls, $\zeta(\pm h) = 0$, Squire modes, and concludes that, since the no-slip condition gives that wall condition, vertical vorticity cannot by itself make the flow unstable: it grows only when the vertical velocity drives it (Section 5.5, p. 216).

## Sources

- D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, PDF version dated 10 June 2026, Section 5.5, "Instabilities of Viscous Shear Flows", the Squire equation (5.64) and the proof that its homogeneous solutions vanishing at both walls decay exponentially, p. 216; [lecture notes (PDF)](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf).
