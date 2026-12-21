# How a wind torque drives accretion

Use a time-independent, axisymmetric disc model. Take an open interval of cylindrical radii $r>0$ and fixed heights $-H\le z\le H$ with $H>0$. Let density $\rho>0$ and the cylindrical components of velocity $u$ and magnetic field $B$ be $C^1$ on a neighbourhood of this strip. Take constant permeability $\mu_0>0$. For a pair of radial and vertical fluxes $F=(F_r,F_z)$ write

$$
D F=\frac1r\partial_r(r F_r)+\partial_z F_z.
$$

Subscript $p$ denotes the pair of components $(r,z)$ and $\phi$ denotes azimuth. Assume the following balances for mass and axial angular momentum, with only advective and magnetic transport:

$$
D(\rho u_p)=0,\qquad
D\left(r\rho u_\phi u_p-\frac{r B_\phi B_p}{\mu_0}\right)=0.
$$

For gravitational constant $G>0$ and central mass $M>0$, take the Keplerian reference rate $\Omega_K=\sqrt{GM/r^3}$. Define the stresses relative to circular motion, the height integral and the surface jump by

$$
W_{j\phi}=\rho u_j(u_\phi-r\Omega_K)-\frac{B_j B_\phi}{\mu_0}
\quad (j=r,z),\qquad
\bar f=\int_{-H}^H f(r,z)\,dz,\qquad
[f]=f(r,H)-f(r,-H).
$$

**Theorem.** The signed accretion rate $\dot M=-2\pi r\,\overline{\rho u_r}$, positive for net inflow, satisfies

$$
\dot M=\frac{4\pi}{\Omega_K}\left(
\frac1r\frac{d}{dr}\big(r^2\overline{W_{r\phi}}\big)+r[W_{z\phi}]
\right).
$$

In particular, suppose the radial term vanishes, $u_\phi=r\Omega_K$ at both faces and the magnetic stresses there are opposite, with $-B_z B_\phi/\mu_0=\tau\ge0$ at the upper face. Only the surface Maxwell stress contributes:

$$
\dot M=\frac{8\pi r\tau}{\Omega_K}.
$$

Thus $\dot M>0$ for $\tau>0$ and $\dot M=0$ for $\tau=0$. If a wind supplies these stresses, the surface term represents its torque on the disc.

## Depends on

- [Circular speed in the Keplerian reference motion](../../classical-mechanics/gravitation-and-orbits/kepler-s-third-law-for-circular-orbits/kepler-circular-speed.md)

## Proof depends on

- [Integral balance across a fixed height interval](../../../Analysis/ordinary-differential-equations/mechanical-and-engineering-models/continuum-balances/has-deriv-at-integral-of-local-conservat.md)

## Sources

- G. R. J. Lesur, [*Magnetohydrodynamics of protoplanetary discs*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/magnetohydrodynamics-of-protoplanetary-discs/0557575DE812AAA9DD8324A5E6F6165A), J. Plasma Phys. 87 (2021), 205870101, pp. 30–33, (4.2), (4.8)–(4.9), (4.12)–(4.14), (4.18)–(4.21); §11.6, pp. 90–91, (11.30), (11.35). We take exact stationarity and axial symmetry so no time derivative remains and the azimuthal averages are trivial. The integration bounds are constant; $\mu_0$ replaces the Gaussian $4\pi$ in the stress.
- X.-N. Bai and J. M. Stone, [*Wind-driven Accretion in Protoplanetary Disks. I. Suppression of the Magnetorotational Instability and Launching of the Magnetocentrifugal Wind*](https://iopscience.iop.org/article/10.1088/0004-637X/769/1/76/pdf), Astrophys. J. 769 (2013), 76, §4.3, pp. 11–12, (21)–(22) and discussion of figure 8: the two-face wind term at a base with zero azimuthal velocity relative to the disc. Their magnetic stress uses units with $\mu_0=1$. We use only their surface term, not their radial estimate.
- J. M. Stone, K. Tomida, C. J. White and K. G. Felker, [*The Athena++ Adaptive Mesh Refinement Framework: Design and Magnetohydrodynamic Solvers*](https://iopscience.iop.org/article/10.3847/1538-4365/ab929b/pdf), Astrophys. J. Suppl. Ser. 249 (2020), 4, §3.1, p. 13, (6a)–(6b), (7); §3.2.4, pp. 15–16, (16) and the paragraph following (17). For our two local laws we take their continuity and axial angular momentum balances before discretisation, set viscosity to zero and restore $\mu_0$ in the magnetic stress. Multiplication of their azimuthal balance by $r$ puts the geometric term inside the radial flux derivative.
- X.-N. Bai, [*Global Simulations of the Inner Regions of Protoplanetary Disks with Comprehensive Disk Microphysics*](https://iopscience.iop.org/article/10.3847/1538-4357/aa7dda/pdf), Astrophys. J. 845 (2017), 75, §2.1, pp. 3–4, (1)–(2), for the local balances with central gravity.
