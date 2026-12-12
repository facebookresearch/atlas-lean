# Solberg–Høiland local stability criteria for baroclinic rotating stars

A differentially rotating, stratified, axisymmetric fluid is stable against local axisymmetric adiabatic perturbations exactly when two inequalities combining the entropy gradient, the pressure gradient and the gradient of specific angular momentum hold. They unify the Schwarzschild criterion for convection and the Rayleigh criterion for rotating flows.

Setting: Consider a stationary axisymmetric ideal gas with adiabatic index $\gamma$, rotating with angular velocity $\Omega(\varpi,z)$ in cylindrical coordinates $(\varpi,\varphi,z)$, with pressure $P$, density $\rho$, specific angular momentum $j=\varpi^2\Omega$ and entropy variable $s=\frac1\gamma\ln(P\rho^{-\gamma})$. The equilibrium satisfies $\nabla P/\rho=-\nabla\Phi+\Omega^2\varpi\,\hat{\boldsymbol\varpi}$, and perturbations are axisymmetric, adiabatic and of short wavelength (local WKB analysis).

**Theorem (Solberg 1936; Høiland 1941).** If at every point

$$
-\frac1\rho\nabla P\cdot\nabla s+\frac{1}{\varpi^3}\frac{\partial j^2}{\partial\varpi}>0
$$

and

$$
-\frac{\partial P}{\partial z}\left(\frac{\partial j^2}{\partial\varpi}\frac{\partial s}{\partial z}-\frac{\partial j^2}{\partial z}\frac{\partial s}{\partial\varpi}\right)>0,
$$

then the configuration is stable against local axisymmetric adiabatic perturbations; if either inequality is reversed at some point, local unstable modes exist there. Without rotation the first inequality reduces to the Schwarzschild criterion, and without stratification it reduces to the Rayleigh criterion $\partial j^2/\partial\varpi>0$.

## Depends on

- [Schwarzschild convection criterion](../stellar-energy-transport/schwarzschild-convection-criterion.md)

## Proof depends on

- [Schwarzschild convection criterion](../stellar-energy-transport/schwarzschild-convection-criterion.md)

## Expansion

1. Write the axisymmetric Euler equations with angular momentum conservation and adiabatic entropy advection.
2. Linearize about the equilibrium for displacements $\boldsymbol\xi=(\xi_\varpi,\xi_z)e^{i(k_\varpi\varpi+k_zz-\omega t)}$ in the short-wavelength Boussinesq limit.
3. Derive the local dispersion relation, which expresses $\omega^2|\mathbf k|^2$ as a quadratic form in $(k_z,-k_\varpi)$ whose coefficients combine the buoyancy terms $-\frac1\rho\partial_iP\,\partial_js$ and the epicyclic terms $\varpi^{-3}\partial_ij^2$.
4. Show that $\omega^2>0$ for every wave vector if and only if the quadratic form is positive definite, i.e. its trace and determinant are positive.
5. Identify the trace with the first criterion and the determinant, using the equilibrium relation between $\nabla P$ and the effective gravity, with the second criterion.
6. Recover the Schwarzschild and Rayleigh limits.

## Sources

- S. A. Balbus, "General local stability criteria for stratified, weakly magnetized rotating systems," The Astrophysical Journal 453 (1995), 380. DOI: 10.1086/176397. Derivation of the local axisymmetric stability criteria, recovering the Høiland criteria in the unmagnetized limit.
- J.-L. Tassoul, Theory of Rotating Stars, Princeton Series in Astrophysics, Princeton University Press, 1978; Princeton Legacy Library reprint ISBN 978-1-4008-6898-8. Chapter on the stability of rotating stars against infinitesimal disturbances, including the Solberg–Høiland criteria.
