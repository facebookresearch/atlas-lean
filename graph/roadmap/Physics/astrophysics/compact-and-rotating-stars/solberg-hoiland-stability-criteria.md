# Solberg–Høiland local stability criteria for baroclinic rotating stars

A differentially rotating, stratified, axisymmetric fluid has no growing local mode for axisymmetric adiabatic perturbations exactly when two inequalities combining the entropy gradient, the pressure gradient and the gradient of specific angular momentum hold. They unify the Schwarzschild criterion for convection and the Rayleigh criterion for rotating flows.

Setting: Consider a stationary axisymmetric ideal gas with adiabatic index $\gamma$, rotating with angular velocity $\Omega(\varpi,z)$ in cylindrical coordinates $(\varpi,\varphi,z)$, with pressure $P$, density $\rho$, specific angular momentum $j=\varpi^2\Omega$ and entropy variable $s=\frac1\gamma\ln(P\rho^{-\gamma})$. The equilibrium satisfies $\nabla P/\rho=-\nabla\Phi+\Omega^2\varpi\,\hat{\boldsymbol\varpi}$, and perturbations are axisymmetric, adiabatic and of short wavelength (local WKB analysis).

**Theorem (Solberg 1936; Høiland 1941; the non-strict form is derived from the quadratic form below).** At regular points with $\rho>0$ and $\varpi>0$, the local no-growth conditions are

$$
-\frac1\rho\nabla P\cdot\nabla s+\frac{1}{\varpi^3}\frac{\partial j^2}{\partial\varpi}\ge 0
$$

and

$$
-\frac{\partial P}{\partial z}\left(\frac{\partial j^2}{\partial\varpi}\frac{\partial s}{\partial z}-\frac{\partial j^2}{\partial z}\frac{\partial s}{\partial\varpi}\right)\ge 0.
$$

Both inequalities hold exactly when every local squared frequency is nonnegative; a negative left side gives a growing mode. Both are strict exactly when the squared frequency is positive for every nonzero wave vector. Without rotation the first inequality reduces to the Schwarzschild criterion, and without stratification it reduces to the Rayleigh criterion $\partial j^2/\partial\varpi\ge0$, or $\partial j^2/\partial\varpi>0$ in the strict form.

## Depends on

- [Schwarzschild convection criterion](../stellar-energy-transport/schwarzschild-convection-criterion.md)

## Proof depends on

- [Schwarzschild convection criterion](../stellar-energy-transport/schwarzschild-convection-criterion.md)

## Expansion

1. Write the axisymmetric Euler equations with angular momentum conservation and adiabatic entropy advection.
2. Linearize about the equilibrium for displacements $\boldsymbol\xi=(\xi_\varpi,\xi_z)e^{i(k_\varpi\varpi+k_zz-\omega t)}$ in the short-wavelength Boussinesq limit.
3. Derive the local dispersion relation, which expresses $\omega^2|\mathbf k|^2$ as a quadratic form in $(k_z,-k_\varpi)$ whose coefficients combine the buoyancy terms $-\frac1\rho\partial_iP\,\partial_js$ and the epicyclic terms $\varpi^{-3}\partial_ij^2$.
4. For every nonzero wave vector, $\omega^2\ge0$ exactly when the form is positive semidefinite, equivalently its trace and determinant are nonnegative. Strict positivity of both trace and determinant is equivalent to $\omega^2>0$ for every nonzero wave vector: this is the positive definite case, without neutral modes.
5. Identify the trace with the first criterion and the determinant, using the equilibrium relation between $\nabla P$ and the effective gravity, with the second criterion; the determinant equals the second left-hand side divided by $\rho\varpi^3$.
6. Recover the Schwarzschild and Rayleigh limits.

## Sources

- S. A. Balbus, "General local stability criteria for stratified, weakly magnetized rotating systems," The Astrophysical Journal 453 (1995), 380. DOI: 10.1086/176397. Derivation of the local axisymmetric stability criteria, for comparison with the hydrodynamic case; the weak-field criterion need not tend to the zero-field criterion.
- J.-L. Tassoul, Theory of Rotating Stars, Princeton Series in Astrophysics, Princeton University Press, 1978; Princeton Legacy Library reprint ISBN 978-1-4008-6898-8. Chapter on the stability of rotating stars against infinitesimal disturbances, including the Solberg–Høiland criteria.
