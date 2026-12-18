# Squire's theorem for inviscid parallel shear flows

An oblique normal-mode solution, with streamwise and spanwise wavenumbers $k_x > 0$ and $k_y > 0$, of the linearized equations for a parallel shear flow of an ideal incompressible fluid in a channel with impermeable walls is mapped to a two-dimensional solution whose streamwise wavenumber is the full wavenumber of the oblique one, with the frequency rescaled by the same factor as the streamwise wavenumber and the same wall-normal velocity profile (the zero solution when that profile vanishes), so a growing oblique disturbance with nonzero vertical velocity comes with a two-dimensional one that grows faster.

Let $h > 0$ and let $U \in C^1([-h, h])$ be real-valued, the profile of the base flow $u = U(z)\,e_x$ of an ideal incompressible fluid in the channel $-h \le z \le h$. For wavenumbers $k_x > 0$ and $k_y \ge 0$ and a frequency $\omega \in \mathbb C$, call a normal-mode solution a quadruple $(\tilde u_x, \tilde u_y, \tilde u_z, \tilde P)$ with $\tilde u_x, \tilde u_y \in C([-h, h]; \mathbb C)$ and $\tilde u_z, \tilde P \in C^1([-h, h]; \mathbb C)$ that solves the Euler equations linearized about the base flow for a disturbance velocity $\tilde u(z)\,e^{i(k_xx + k_yy - \omega t)}$ and a pressure disturbance $\rho\tilde P(z)\,e^{i(k_xx + k_yy - \omega t)}$, where $\rho$ is the density:

$$i(k_xU - \omega)\tilde u_x + U'\tilde u_z = -ik_x\tilde P, \qquad i(k_xU - \omega)\tilde u_y = -ik_y\tilde P, \qquad i(k_xU - \omega)\tilde u_z = -\tilde P',$$

$$ik_x\tilde u_x + ik_y\tilde u_y + \tilde u_z' = 0 \qquad (-h \le z \le h),$$

with impermeable walls, $\tilde u_z(-h) = \tilde u_z(h) = 0$. Let $k_x > 0$ and $k_y > 0$, and put $K = \sqrt{k_x^2 + k_y^2}$.

If $(\tilde u_x, \tilde u_y, \tilde u_z, \tilde P)$ is a normal-mode solution with wavenumbers $(k_x, k_y)$ and frequency $\omega$, then, with

$$v = \frac{k_x\tilde u_x + k_y\tilde u_y}{K}, \qquad \hat\omega = \frac{K}{k_x}\,\omega, \qquad \hat P = \frac{K}{k_x}\,\tilde P,$$

the quadruple $(v, 0, \tilde u_z, \hat P)$ is a normal-mode solution with wavenumbers $(K, 0)$ and frequency $\hat\omega$, and it has the same vertical velocity $\tilde u_z$. In particular, if $\operatorname{Im}\omega > 0$ and $\tilde u_z$ is not identically zero, there is a two-dimensional normal-mode solution with nonzero vertical velocity and growth rate

$$\operatorname{Im}\hat\omega = \frac{K}{k_x}\operatorname{Im}\omega \ >\ \operatorname{Im}\omega .$$

## Depends on

None.

## Proof depends on

- [Modulus of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md): $|e^{-i\omega t}| = e^{\operatorname{Im}\omega\, t}$, so the time factor $e^{-i\omega t}$ grows exactly when $\operatorname{Im}\omega > 0$, and the rescaling multiplies $\operatorname{Im}\omega$ by a positive factor.

## Remarks

The source's claims beyond the statement above. The rescaling changes the size of a growth rate but not its sign, so in this channel problem a growing oblique normal mode exists only if a growing two-dimensional one does; the source therefore studies the onset of instability with two-dimensional disturbances, through the Rayleigh equation of [Rayleigh's inflection-point criterion](../rotational-fluid-motion/rayleigh-s-inflection-point-criterion.md) (Section 5.4, pp. 206–207).

## Sources

- D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, PDF version dated 10 June 2026, Section 5.4, "Instabilities of Inviscid Shear Flows", the linearized equations (5.41)–(5.44), Squire's theorem and its proof through (5.45)–(5.46), pp. 205–207; [lecture notes (PDF)](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf).
