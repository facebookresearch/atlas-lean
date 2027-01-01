# Energy transport of magnetised gas under a potential

Take a classical [ideal MHD solution for a compressible perfect gas](../ideal-mhd-dynamics.md)
on an open region of $\mathbb R^3$ over an open time interval. The density
$\rho>0$, pressure $p>0$, temperature $T>0$, velocity $u$, magnetic induction
$B$ and gravitational potential $\Phi$ are jointly $C^1$. The constants are
$\gamma>1$, $R>0$ and $\mu_0>0$, with $p=R\rho T$. The gravitational
acceleration is $-\nabla\Phi$ and the electric field is $E=-u\times B$.

Write $e$ for the specific internal energy and $h$ for the specific enthalpy:

$$
e=\frac{p}{(\gamma-1)\rho},\qquad h=e+\frac{p}{\rho}.
$$

The energy density and flux of the gas and magnetic field are

$$
\begin{aligned}
\mathcal E_{\mathrm{gas}}&=\rho\left(\frac{|u|^2}{2}+e\right)
  +\frac{|B|^2}{2\mu_0},\\
F_{\mathrm{gas}}&=\rho u\left(\frac{|u|^2}{2}+h\right)
  +\frac{E\times B}{\mu_0}.
\end{aligned}
$$

Here $E\times B/\mu_0$ is the Poynting flux. With spatial derivatives taken
at fixed time, the gravitational work gives the pointwise balance

$$
\partial_t\mathcal E_{\mathrm{gas}}+\nabla\cdot F_{\mathrm{gas}}
=-\rho u\cdot\nabla\Phi.
$$

## Depends on

- [Ideal MHD balances and electric field](../ideal-mhd-dynamics.md)
- [Spatial divergence](../../../fields-electromagnetism/electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-divergence.md)
- [Euclidean cross product](../../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross.md)

## Proof depends on

- [Spatial curl](../../../fields-electromagnetism/electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-curl.md)
- [Product rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Antisymmetry of the cross product](../../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross-anticomm.md)
- [Cyclic symmetry of the scalar triple product](../../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/inner-cross-permutation.md)

## Expansion

Separate pressure work in the enthalpy flux from the exchange of energy
between the moving gas and the magnetic field.

## Remarks

The source's claims beyond the statement above.

Wilczyński, Hughes and Kersalé, §2.1, use uniform gravitational acceleration.
Stone and coauthors, §2, use unit permeability and no gravity, and expand the
cross products in the flux.

## Sources

The gas and magnetic energy balance is derived here. The references give the model and conventions.

- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), J. Plasma Phys. 82 (2016), 205820301, pp. 7–9, (2.12), (2.14), (2.21)–(2.22); pp. 13–15, (3.8)–(3.11), (3.23)–(3.27), for the gas and field equations; §4.2, pp. 20–21, (4.6)–(4.17), for the enthalpy and Poynting conventions (not read; unverified).
- F. Wilczyński, D. W. Hughes and E. Kersalé, [*Magnetic buoyancy instability and the anelastic approximation: regime of validity and relationship with compressible and Boussinesq descriptions*](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/magnetic-buoyancy-instability-and-the-anelastic-approximation-regime-of-validity-and-relationship-with-compressible-and-boussinesq-descriptions/2EBC2238601C87C4EEF1AC852454D8BA), J. Fluid Mech. 942 (2022), A46, §2.1, pp. 5–6, (2.1)–(2.5), for the perfect-gas balances with gravitational acceleration (not read; unverified).
- J. M. Stone, T. A. Gardiner, P. Teuben, J. F. Hawley and J. B. Simon, [*Athena: A New Code for Astrophysical MHD*](https://iopscience.iop.org/article/10.1086/588755/pdf), Astrophys. J. Suppl. Ser. 178 (2008), 137–177, §2, p. 138, (1)–(5), for the magnetic and gas contributions with perfect-gas closure (not read; unverified).
