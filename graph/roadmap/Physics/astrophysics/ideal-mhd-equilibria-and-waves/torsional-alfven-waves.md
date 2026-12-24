# Torsional Alfvén waves

Consider the axisymmetric torsional model of ideal MHD. Its physical setting is a small azimuthal perturbation of a static gas with a poloidal field. The reduced system retains induction and azimuthal momentum, not the meridional equations of motion. The implication below applies to every solution of that system. Use cylindrical coordinates $(r,\phi,z)$ and unit vectors $e_r,e_\phi,e_z$. On an open set of $(r,z)$ with $r>0$, fix a positive density $\rho(r,z)$ and a solenoidal poloidal field $B_p=B_r(r,z)e_r+B_z(r,z)e_z$, both $C^1$ and independent of time. Put

$$
L=B_r\partial_r+B_z\partial_z.
$$

Let $\mu_0>0$ be constant permeability. On an open time interval take angular velocity $\Omega(r,z,t)$ and toroidal field component $b(r,z,t)$ of class $C^2$. Take $r\Omega e_\phi$ as the velocity and $B_p+b e_\phi$ as the full field. With neither viscosity nor resistivity, assume

$$
\partial_t b=r L\Omega,\qquad
\rho r\,\partial_t\Omega=\frac{1}{\mu_0 r}L(rb).
$$

**Theorem.** The angular velocity obeys the torsional wave equation

$$
\partial_t^2\Omega=\frac{1}{\mu_0\rho r^2}L\big(r^2L\Omega\big).
$$

For $B_p=B_*e_z$ with constant $B_*\in\mathbb R$, this reads $\partial_t^2\Omega=(B_*^2/(\mu_0\rho))\partial_z^2\Omega$.

## Depends on

- [Induction and momentum in ideal MHD](ideal-mhd-dynamics.md)

## Proof depends on

None.

## Sources

- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), J. Plasma Phys. 82 (2016), 205820301, §3.1.3, p. 14, (3.16); §3.2.3, p. 17, (3.40)–(3.46) and the qualification following (3.46). We name the spatial derivative $L$ and state the implication within the reduced system.
- R. Soler, J. Terradas, R. Oliver and J. L. Ballester, [*Propagation of Torsional Alfvén Waves from the Photosphere to the Corona: Reflection, Transmission, and Heating in Expanding Flux Tubes*](https://iopscience.iop.org/article/10.3847/1538-4357/aa6d7f/pdf), Astrophys. J. 840 (2017), 20, §2, pp. 2–3, (1) and the static atmosphere on p. 3; §3.1, p. 5, the linear perturbations following (17); §3.3, pp. 6–7, the azimuthal restriction and (35)–(37). Their flux-coordinate version uses the radius $R$ at the tube wall and azimuthal velocity $R\Omega$. Only the terms without neutral drag are used here.
