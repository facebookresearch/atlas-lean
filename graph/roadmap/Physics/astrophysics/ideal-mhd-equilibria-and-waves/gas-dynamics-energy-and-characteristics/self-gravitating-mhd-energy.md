# Local energy conservation in self-gravitating ideal MHD

Take a classical [perfect-gas solution of ideal MHD](../ideal-mhd-dynamics.md) on an open region in $\mathbb R^3$ over an open time interval. Write $\rho>0$ for density, $p>0$ for gas pressure, $u$ for velocity, $B$ for magnetic induction and $E=-u\times B$ for the electric field. These fields are $C^1$. Fix permeability $\mu_0>0$, heat-capacity ratio $\gamma>1$ and Newton's constant $G>0$. In addition require [Poisson's equation](euler-poisson-gas.md), $\Delta\Phi=4\pi G\rho$, for the potential giving acceleration $-\nabla\Phi$. Assume all partial derivatives of $\Phi$ through two spatial differentiations and one time differentiation exist continuously in any order, including the mixed derivatives.

Use the adiabatic pressure equation $(\partial_t+u\cdot\nabla)p=-\gamma p\,\nabla\cdot u$. Write

$$
e=\frac{p}{(\gamma-1)\rho},\qquad h=e+\frac{p}{\rho}
$$

for specific internal energy and specific enthalpy, respectively.

**Claim (derived here).** The energy density $\mathcal E$ and flux $F$ given by

$$
\begin{aligned}
\mathcal E&=\rho\left(\frac{|u|^2}{2}+e\right)
          +\frac{|B|^2}{2\mu_0}-\frac{|\nabla\Phi|^2}{8\pi G},\\
F&=\rho u\left(\frac{|u|^2}{2}+h+\Phi\right)
   +\frac{E\times B}{\mu_0}
   +\frac{\Phi}{4\pi G}\,\partial_t\nabla\Phi
\end{aligned}
$$

satisfy the pointwise conservation law

$$
\partial_t\mathcal E+\nabla\cdot F=0.
$$

Here $E\times B/\mu_0$ is the Poynting flux. The gravitational contribution to $\mathcal E$ is nonpositive, and the flux accounts for changes in the field.

## Expansion

Distinguish two contributions: energy carried by magnetised gas under gravity and energy stored by gravity itself. Use the same density and potential for both. The target is a pointwise balance for their sum, with both Poynting transport and a flux involving the changing gravitational field.

## Depends on

- [Ideal MHD balances and electric field](../ideal-mhd-dynamics.md)
- [Gravitational coupling of potential and density](euler-poisson-gas.md)
- [Spatial divergence](../../../fields-electromagnetism/electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-divergence.md)
- [Euclidean cross product](../../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross.md)

## Proof depends on

- [Spatial curl](../../../fields-electromagnetism/electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-curl.md)
- [Cyclic symmetry of the scalar triple product](../../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/inner-cross-permutation.md)

## Sources

The coupled perfect-gas balance is derived here. The references specify the model and the conventions for its energy terms.

- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), J. Plasma Phys. 82 (2016), 205820301, pp. 7–9, (2.12), (2.14), (2.21)–(2.22); pp. 13–15, (3.8)–(3.11), (3.23)–(3.27), for the gas and field equations; §4.2, pp. 20–21, (4.6)–(4.17), for the enthalpy and Poynting conventions and the field-energy term in (4.17).
- F. Wilczyński, D. W. Hughes and E. Kersalé, [*Magnetic buoyancy instability and the anelastic approximation: regime of validity and relationship with compressible and Boussinesq descriptions*](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/magnetic-buoyancy-instability-and-the-anelastic-approximation-regime-of-validity-and-relationship-with-compressible-and-boussinesq-descriptions/2EBC2238601C87C4EEF1AC852454D8BA), J. Fluid Mech. 942 (2022), A46, §2.1, pp. 5–6, (2.1)–(2.5), for the perfect-gas balances with gravitational acceleration. We couple gravity to density rather than prescribing their uniform acceleration.
- P. D. Mullen, T. Hanawa and C. F. Gammie, [*An Extension of the Athena++ Framework for Fully Conservative Self-gravitating Hydrodynamics*](https://iopscience.iop.org/article/10.3847/1538-4365/abcfbd/pdf), Astrophys. J. Suppl. Ser. 252 (2021), 30, §2.1, p. 2, (1)–(6), (13)–(16), (19). Their nonmagnetic balance uses $g=-\nabla\Phi$ and internal energy per volume rather than per mass.
- J. M. Stone, T. A. Gardiner, P. Teuben, J. F. Hawley and J. B. Simon, [*Athena: A New Code for Astrophysical MHD*](https://iopscience.iop.org/article/10.1086/588755/pdf), Astrophys. J. Suppl. Ser. 178 (2008), 137–177, §2, p. 138, (1)–(5), for the magnetic and gas contributions with unit permeability, perfect-gas closure and no gravity. Their flux expands the cross products.
