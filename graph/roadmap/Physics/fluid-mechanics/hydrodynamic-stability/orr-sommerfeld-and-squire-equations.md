# Orr–Sommerfeld and Squire equations

A normal-mode disturbance of a parallel shear flow of a viscous incompressible fluid is governed by two equations: a fourth-order equation for the wall-normal velocity, the Orr–Sommerfeld equation, and a second-order equation for the wall-normal vorticity forced by that velocity, the Squire equation.

Let $h > 0$ and $\nu > 0$, and let $U \in C^2([-h, h])$ be real-valued, the profile of a parallel shear flow $u = U(z)\,e_x$ in the channel $-h \le z \le h$ of a fluid with kinematic viscosity $\nu$. Let $k_x > 0$ and $k_y \ge 0$, put $k^2 = k_x^2 + k_y^2$, let $\omega \in \mathbb C$, and write $D = d/dz$. Suppose that $\tilde u_x, \tilde u_y \in C^2([-h, h]; \mathbb C)$, $\tilde u_z \in C^4([-h, h]; \mathbb C)$ and $\tilde P \in C^3([-h, h]; \mathbb C)$ satisfy the following system, the incompressible Navier–Stokes equations linearized about this flow for a disturbance velocity $\tilde u(z)\,e^{i(k_xx + k_yy - \omega t)}$ and a pressure disturbance $\rho\tilde P(z)\,e^{i(k_xx + k_yy - \omega t)}$, where $\rho$ is the density:

$$i(k_xU - \omega)\tilde u_x + U'\tilde u_z = -ik_x\tilde P + \nu(D^2 - k^2)\tilde u_x,$$

$$i(k_xU - \omega)\tilde u_y = -ik_y\tilde P + \nu(D^2 - k^2)\tilde u_y,$$

$$i(k_xU - \omega)\tilde u_z = -D\tilde P + \nu(D^2 - k^2)\tilde u_z,$$

$$ik_x\tilde u_x + ik_y\tilde u_y + D\tilde u_z = 0 \qquad (-h \le z \le h).$$

Then:

1. The pressure satisfies $(D^2 - k^2)\tilde P = -2ik_xU'\tilde u_z$.

2. The vertical velocity satisfies the Orr–Sommerfeld equation

    $$\Big[i(k_xU - \omega)(D^2 - k^2) - ik_xU'' - \nu(D^2 - k^2)^2\Big]\tilde u_z = 0 .$$

3. The vertical vorticity $\zeta = ik_x\tilde u_y - ik_y\tilde u_x$ satisfies the Squire equation

    $$\Big[i(k_xU - \omega) - \nu(D^2 - k^2)\Big]\zeta = ik_yU'\tilde u_z .$$

4. If the disturbance satisfies the no-slip condition $\tilde u_x = \tilde u_y = \tilde u_z = 0$ at $z = \pm h$, then $\tilde u_z = D\tilde u_z = \zeta = 0$ at $z = \pm h$.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. For two-dimensional disturbances, the vanishing-viscosity form of the Orr–Sommerfeld equation recovers the Rayleigh equation of [Rayleigh's inflection-point criterion](../rotational-fluid-motion/rayleigh-s-inflection-point-criterion.md) (Section 5.5, p. 215). Since solutions of the Squire equation without vertical velocity that vanish at both walls, $\zeta(\pm h) = 0$, decay ([Squire modes of a viscous parallel shear flow decay](squire-modes-of-a-viscous-parallel-shear-flow-decay.md)), the vertical vorticity of a mode satisfying the no-slip conditions of item 4 can grow only when the vertical velocity drives it (p. 216). For plane Poiseuille flow $U(z) = \alpha(h^2 - z^2)$, with the streamwise axis oriented so that $\alpha > 0$ and Reynolds number $\mathrm{Re} = \alpha h^3/\nu$, the source reports that the eigenvalue problem, the Orr–Sommerfeld equation with the no-slip conditions $\tilde u_z = D\tilde u_z = 0$ at both walls, must be solved numerically, and that a computation it attributes to Orszag (1971) finds that a growing two-dimensional mode exists, for some streamwise wavenumber, exactly when the Reynolds number exceeds a critical value of about $5772$; viscosity thus destabilizes a flow that, without viscosity and with impermeable walls, has no growing normal mode (Section 5.5.1, p. 217; compare [Rayleigh's inflection-point criterion](../rotational-fluid-motion/rayleigh-s-inflection-point-criterion.md)). It contrasts these linear predictions with experiments, in which plane Poiseuille flow is usually already turbulent near $\mathrm{Re} = 2000$, and attributes the gap to disturbances of finite amplitude (p. 218).

## Sources

- D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, PDF version dated 10 June 2026, Section 5.5, "Instabilities of Viscous Shear Flows", the linearized equations (5.59)–(5.62), the Orr–Sommerfeld equation (5.63), the boundary conditions and the Squire equation (5.64), pp. 214–216, and Section 5.5.1, "Poiseuille Flow Revisited", pp. 217–218; [lecture notes (PDF)](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf).
