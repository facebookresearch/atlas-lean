# Kelvin–Helmholtz instability of a vortex sheet

Two inviscid fluid layers sliding past each other along a flat interface have, in the linearized theory, normal modes whose frequency solves a quadratic. For unequal layer velocities without gravity or surface tension, every wavelength has a growing mode; gravity with the heavier fluid below stabilizes long waves, surface tension stabilizes short ones, and with both a finite velocity difference is needed.

Let $\rho_1, \rho_2 > 0$, $U_1, U_2 \in \mathbb R$, $g \ge 0$ and $\gamma \ge 0$. In the base state, fluid 1 of density $\rho_1$ fills $z > 0$ with velocity $U_1 e_x$, fluid 2 of density $\rho_2$ fills $z < 0$ with velocity $U_2 e_x$, gravity is $-g e_z$, and the interface $z = 0$ carries surface tension $\gamma$. The linearized problem for two-dimensional irrotational disturbances, with velocity potentials $\phi_1(x, z, t)$ for $z > 0$ and $\phi_2(x, z, t)$ for $z < 0$ and interface displacement $z = \eta(x, t)$, is

$$\Delta\phi_1 = 0 \ (z > 0), \qquad \Delta\phi_2 = 0 \ (z < 0), \qquad \phi_1 \to 0 \ (z \to +\infty), \qquad \phi_2 \to 0 \ (z \to -\infty),$$

together with the kinematic and pressure conditions at $z = 0$,

$$\frac{\partial\phi_j}{\partial z} = \frac{\partial\eta}{\partial t} + U_j\frac{\partial\eta}{\partial x} \quad (j = 1, 2),$$

$$\rho_1\Big(\frac{\partial\phi_1}{\partial t} + U_1\frac{\partial\phi_1}{\partial x}\Big) - \rho_2\Big(\frac{\partial\phi_2}{\partial t} + U_2\frac{\partial\phi_2}{\partial x}\Big) + g(\rho_1 - \rho_2)\eta = -\gamma\frac{\partial^2\eta}{\partial x^2} .$$

Fix a wavenumber $k > 0$ and $\omega \in \mathbb C$, and write $E = e^{i(kx - \omega t)}$. Then:

1. The problem has a solution $\eta = \eta_0 E$, $\phi_1 = A_1 e^{-kz}E$, $\phi_2 = A_2 e^{kz}E$ with $\eta_0 \neq 0$ if and only if

    $$\rho_1(\omega - kU_1)^2 + \rho_2(\omega - kU_2)^2 = \gamma k^3 + gk(\rho_2 - \rho_1) .$$

2. The two roots are

    $$\omega = \frac{k(\rho_1U_1 + \rho_2U_2) \pm \sqrt{D(k)}}{\rho_1 + \rho_2}, \qquad D(k) = (\rho_1 + \rho_2)\big(\gamma k^3 + gk(\rho_2 - \rho_1)\big) - \rho_1\rho_2k^2(U_1 - U_2)^2 .$$

    A root with $\operatorname{Im}\omega > 0$, a mode that grows exponentially in time, exists if and only if $D(k) < 0$.

3. If $g = \gamma = 0$ and $U_1 \neq U_2$, every $k > 0$ has a growing mode, with growth rate

    $$\operatorname{Im}\omega = \frac{\sqrt{\rho_1\rho_2}}{\rho_1 + \rho_2}\,|U_1 - U_2|\,k .$$

4. If $g > 0$, $\gamma > 0$ and $\rho_2 > \rho_1$, some $k > 0$ has a growing mode if and only if

    $$(U_1 - U_2)^2 > \frac{2(\rho_1 + \rho_2)}{\rho_1\rho_2}\sqrt{\gamma g(\rho_2 - \rho_1)} .$$

## Depends on

None.

## Proof depends on

None.

## Expansion

Decay away from the interface forces the $z$-dependence $e^{\mp kz}$ of the two potentials. The kinematic conditions give $kA_1 = i(\omega - kU_1)\eta_0$ and $kA_2 = -i(\omega - kU_2)\eta_0$, and substituting them into the pressure condition gives the quadratic of item 1, which is equivalent to

$$(\rho_1 + \rho_2)\omega^2 - 2k\omega(\rho_1U_1 + \rho_2U_2) + k^2(\rho_1U_1^2 + \rho_2U_2^2) = \gamma k^3 - gk(\rho_1 - \rho_2) .$$

Item 4 follows because $D(k) < 0$ means

$$(U_1 - U_2)^2 > \frac{\rho_1 + \rho_2}{\rho_1\rho_2}\Big(\gamma k + \frac{g(\rho_2 - \rho_1)}{k}\Big),$$

and the right side is smallest at $k^2 = g(\rho_2 - \rho_1)/\gamma$. With $U_1 = U_2 = 0$ and $\rho_1 > \rho_2$ the same relation describes the Rayleigh–Taylor instability of a heavy fluid above a light one. The interface carries a sheet of vorticity of strength $U_1 - U_2$ per unit length. A linear mode remains sinusoidal; roll-up can occur during the subsequent nonlinear evolution. In a real fluid, viscosity smooths the sheet into a shear layer and limits this analysis to wavelengths long compared with the layer thickness.

## Sources

- D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, Section 5.1, "Kelvin-Helmholtz Instability", boundary conditions (5.2)–(5.6), Section 5.1.1, Eqs. (5.7)–(5.9), Section 5.1.3, "Gravity Helps. Surface Tension Helps Too.", Eqs. (5.10)–(5.11) and the threshold that follows them, and Section 5.1.4, "The Rayleigh-Taylor Instability", pp. 183–191; [lecture notes (PDF)](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf). Published as D. Tong, *Fluid Mechanics*, Lectures on Theoretical Physics, Volume 4, Cambridge University Press.
