# Chandrasekhar's general relativistic radial dynamical instability theorem

In Newtonian theory a star passes the homologous trial test for stability against radial pulsations when its pressure-averaged adiabatic index exceeds $4/3$. Chandrasekhar showed that general relativity raises the critical index by an amount proportional to the compactness $2GM/(Rc^2)$, so stars with adiabatic index close to $4/3$ become unstable at finite radius, well before reaching the Schwarzschild radius.

Setting: Consider a static spherically symmetric perfect-fluid star in general relativity with energy density $\rho$, isotropic pressure $p$, mass $M$ and radius $R$, and linear adiabatic radial perturbations with Lagrangian displacement $\xi(r)e^{i\sigma t}$. The adiabatic index of the perturbation is $\Gamma_1=\frac{\rho+p}{p}\left(\frac{\partial p}{\partial\rho}\right)_s$. Assume a regular equilibrium of finite radius with $p>0$, $\rho+p>0$ and $(\partial p/\partial\rho)_s>0$ in the interior, so that $\Gamma_1p>0$ there, and the usual regularity at the surface, under which the radial pulsation problem has a discrete spectrum. Admissible displacements are regular at the center and have vanishing Lagrangian pressure perturbation at the surface.

**Theorem (Chandrasekhar 1964).**

1. The radial perturbation equations form a self-adjoint Sturm–Liouville problem for $\sigma^2$; the fundamental eigenvalue $\sigma_0^2$ is the minimum of the associated Rayleigh quotient over admissible displacements, and the star is dynamically unstable if and only if $\sigma_0^2<0$.
2. Suppose that $\Gamma_1-\frac43=O(2GM/(Rc^2))$ uniformly in the star. To first post-Newtonian order, where the products of this deviation with relativistic corrections are dropped, and with the homologous trial displacement, the star is dynamically unstable if

    $$
    \bar\Gamma_1< \frac43+K\,\frac{2GM}{Rc^2},\qquad \bar\Gamma_1=\frac{\int_0^R\Gamma_1\,p\,r^2\,dr}{\int_0^Rp\,r^2\,dr}.
    $$

Here $K>0$ depends only on the Newtonian density profile; for a homogeneous sphere $K=19/42$.

## Depends on

- [Einstein equation with matter](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)
- [Virial theorem for a star](../stellar-structure/virial-theorem-for-a-star.md)

## Proof depends on

- [Einstein equation with matter](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)

## Expansion

1. Write the static Einstein equations and the TOV equation for a perfect fluid.
2. Linearize the time-dependent spherically symmetric Einstein–Euler system about the static star, introducing $\xi$ and the Lagrangian perturbations of $\rho$, $p$ and the metric functions.
3. Eliminate the metric perturbations to obtain a second-order equation in $\xi$ with eigenvalue $\sigma^2$, and verify self-adjointness under the boundary conditions.
4. Derive the variational characterization of $\sigma_0^2$ as the minimum of a Rayleigh quotient.
5. Expand the quotient to first post-Newtonian order with the homologous trial displacement, recovering the Newtonian criterion $\bar\Gamma_1>4/3$ at leading order.
6. Evaluate the relativistic correction to obtain the constant $K$, and compute $K=19/42$ for uniform density.

## Sources

- S. Chandrasekhar, "Dynamical instability of gaseous masses approaching the Schwarzschild limit in general relativity," Physical Review Letters 12 (1964), 114. DOI: 10.1103/PhysRevLett.12.114. Erratum: Physical Review Letters 12 (1964), 437. DOI: 10.1103/PhysRevLett.12.437.2. Variational principle for radial oscillations and the post-Newtonian critical adiabatic index.
- S. Chandrasekhar, "The dynamical instability of gaseous masses approaching the Schwarzschild limit in general relativity," The Astrophysical Journal 140 (1964), 417. ADS bibcode 1964ApJ...140..417C. Full derivation of the variational principle and the post-Newtonian constant $K$.
