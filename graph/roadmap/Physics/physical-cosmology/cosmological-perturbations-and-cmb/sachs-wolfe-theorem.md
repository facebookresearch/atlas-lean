# Sachs–Wolfe theorem

The temperature of the cosmic microwave background seen in a direction is shifted by the gravitational potential at last scattering, by Doppler terms and by the time variation of the potentials along the line of sight; for adiabatic perturbations in matter domination the large-scale anisotropy is one third of the potential at emission.

Setting: units $c = 8\pi G = 1$, spatially flat FLRW with linear scalar perturbations in longitudinal gauge, $g = a^2\big(-(1 + 2\Phi)d\eta^2 + (1 - 2\Psi)\delta_{ij}dx^i dx^j\big)$. Photons decouple instantaneously at conformal time $\eta_*$ from a local blackbody of temperature $\bar T(\eta_*)(1 + \Theta_0)$ whose matter has peculiar velocity $\boldsymbol v_e$, then stream freely along null geodesics to an observer at the origin at $\eta_0$ with peculiar velocity $\boldsymbol v_o$. The direction of observation is $\hat{\boldsymbol n}$, the emission point is $\boldsymbol x_* = (\eta_0 - \eta_*)\hat{\boldsymbol n}$, and $\Theta(\hat{\boldsymbol n})$ is the fractional temperature perturbation observed.

**Theorem (Sachs–Wolfe 1967).** To first order the observed spectrum in each direction is blackbody, with

$$
\Theta(\hat{\boldsymbol n}) = \Theta_0(\eta_*,\boldsymbol x_*) + \Phi(\eta_*,\boldsymbol x_*) - \Phi(\eta_0,0) + \hat{\boldsymbol n}\cdot(\boldsymbol v_o - \boldsymbol v_e) + \int_{\eta_*}^{\eta_0}\big(\Phi' + \Psi'\big)\big(\eta, (\eta_0 - \eta)\hat{\boldsymbol n}\big)\, d\eta.
$$

The last term is the integrated Sachs–Wolfe effect and vanishes when the potentials are constant in time. If at $\eta_*$ the universe is matter dominated, the anisotropic stress vanishes ($\Phi = \Psi$) and the perturbation is adiabatic and superhorizon, then $\Theta_0 = -\tfrac23\Phi$, so the ordinary Sachs–Wolfe term is $\Theta = \tfrac13\Phi(\eta_*,\boldsymbol x_*) = \tfrac15\mathcal{R}$, with $\mathcal{R}$ the conserved comoving curvature perturbation.

## Depends on

- [Bardeen gauge-invariant scalar–vector–tensor perturbation theorem](bardeen-gauge-invariant-svt-decomposition.md)
- [Geodesic motion and proper time](../general-relativity-foundations/geodesic-motion-proper-time.md)
- [Weinberg's adiabatic modes theorem](weinberg-adiabatic-modes-theorem.md)

## Proof depends on

- [Bardeen gauge-invariant scalar–vector–tensor perturbation theorem](bardeen-gauge-invariant-svt-decomposition.md)
- [Geodesic motion and proper time](../general-relativity-foundations/geodesic-motion-proper-time.md)
- [Weinberg's adiabatic modes theorem](weinberg-adiabatic-modes-theorem.md)

## Expansion

1. Use conformal invariance of null geodesics to reduce photon propagation to the metric $-(1 + 2\Phi)d\eta^2 + (1 - 2\Psi)\delta_{ij}dx^i dx^j$.
2. Show that the comoving energy $aE$ measured by observers at rest in these coordinates satisfies $\frac{d}{d\eta}\ln(aE) = -\frac{d\Phi}{d\eta} + \Phi' + \Psi'$, where $\frac{d}{d\eta}$ is the derivative along the ray.
3. Integrate from emission to observation and add the Doppler shifts between the coordinate-static and matter rest frames at both ends.
4. Show that a blackbody stays a blackbody with temperature scaling like $aE$.
5. From the $00$ Einstein equation on superhorizon scales in matter domination derive $\delta_m = -2\Phi$, and from adiabaticity $\Theta_0 = \tfrac14\delta_\gamma = \tfrac13\delta_m$.
6. Use $\Phi = \tfrac35\mathcal{R}$ from the adiabatic modes theorem.

## Sources

- R. K. Sachs and A. M. Wolfe, "Perturbations of a cosmological model and angular variations of the microwave background", The Astrophysical Journal 147 (1967), 73–90 (ADS bibcode 1967ApJ...147...73S). Original derivation.
- V. Mukhanov, Physical Foundations of Cosmology, Cambridge University Press, 2005. ISBN 978-0-521-56398-7. Chapter 9.
- S. Weinberg, Cosmology, Oxford University Press, 2008. ISBN 978-0-19-852682-7. Chapter 7.
