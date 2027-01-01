# Speed of a thin vortex ring with a circular core

Consider an isolated axisymmetric vortex ring without swirl in an ideal incompressible liquid of uniform density filling $\mathbb R^3$, at rest at infinity with no external forces. Take continuous velocity and pressure, smooth within the core and its exterior, solving the Euler equations there. The core boundary is a smooth material surface, with smooth one-sided traces of the fields. Write $x$ for axial position and $s$ for cylindrical radius. On every compact subinterval of the motion a common ball encloses the core, and the fluid speed is uniformly $O(r^{-2})$ as $r=\sqrt{x^2+s^2}$ tends to infinity.

The bounded azimuthal vorticity $\omega$ has one sign throughout the core and vanishes outside it. Orient the axis to give $\omega>0$ in the core. Its bounded meridional section $D$ lies in $s>0$ and has positive area. Let $\kappa=\iint_D\omega\,dx\,ds$ denote its circulation. Define the mean radius $R>0$ and axial position $x_0$ by

$$
R^2=\frac{1}{\kappa}\iint s^2\omega\,dx\,ds,\qquad
x_0=\frac{1}{\kappa R^2}\iint xs^2\omega\,dx\,ds,
$$

integrating over the meridional core section.

For the entire thin-ring calculation, approximate $D$ by a disk $D_a$ centred at $(x_0,R)$ with radius $0<a\ll R$, preserving the total circulation. Use the same uniform vorticity

$$
\omega_0=\frac{\kappa}{\pi a^2}
$$

throughout this disk in the stream function, the energy and the core rotation term. For a field point $(x,s)$ in the section and a source point $(x',s')$ there, set

$$
r_1^2=(x-x')^2+(s-s')^2,\qquad
r_2^2=(x-x')^2+(s+s')^2,
$$

where $r_1,r_2$ are nonnegative. Apply the thin-ring approximation only for $0<r_1\ll r_2$. For modulus $k=(r_2-r_1)/(r_2+r_1)$ approximate the complete elliptic integrals of first and second kind by

$$
K(k)\simeq\tfrac12\log\frac{16}{1-k^2},\qquad E(k)\simeq1.
$$

Replace the cylindrical radius in the prefactor by $R$, keeping the separation $r_1$ in the logarithm. Use the stream function $\psi$ normalised to vanish on the axis, with axial and radial velocities $-\psi_s/s$ and $\psi_x/s$, respectively. Its approximation in the core is

$$
\psi(x,s)\simeq-\frac{\omega_0 R}{2\pi}
\iint_{D_a}\left(\log\frac{8R}{r_1}-2\right)\,dx'\,ds'.
$$

The logarithmic singularity is integrated as an improper integral, excluding $r_1<\varepsilon$ and taking $\varepsilon\downarrow0$. Including the core rotation term in the axial motion balance gives the following speed in this uniform circular-core approximation:

$$
\frac{dx_0}{dt}\simeq\frac{\kappa}{4\pi R}
\left(\log\frac{8R}{a}-\frac14\right).
$$

## Depends on

None.

## Proof depends on

- [Jensen's formula](../../../../Analysis/complex-analysis/entire-functions/value-distribution-and-zeros/jensen-formula.md) for the circular mean of the logarithmic kernel.
- [Planar Green theorem (item 2)](../../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md) for circulation around the core.
- [Local integrability of the Newtonian and logarithmic kernels](../../../../Analysis/potential-theory/fundamental-solutions-of-the-laplacian/newtonian-potentials-of-volume-sources/local-integrability-of-the-newtonian-and-logarithmic-kernels.md) in dimension two, at coincidence.
- [Axial impulse and energy of coaxial circular vortices](impulse-and-energy-of-coaxial-vortices.md)
- [Impulse of a spatial vortex system](impulse-of-a-spatial-vortex-system.md) for conservation of axial impulse.
- [Kelvin's circulation theorem](../kelvin-s-circulation-theorem.md) for material circuits within smooth fluid regions.

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Ch. VI, Art. 119, (1)–(2) and the far-field argument, p. 162; Ch. VII, Art. 146, opening and (1) with the interface discussion, pp. 203–204; Art. 161, (1)–(2), (6), (9)–(12), pp. 236–237; Art. 162, (1)–(6), pp. 239–240; Art. 163, (1)–(7), pp. 240–241.
