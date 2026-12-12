# Shakura–Sunyaev thin accretion disk dissipation

In a steady, geometrically thin Keplerian accretion disk, angular-momentum conservation fixes the viscous torque, and hence the local rate of viscous dissipation, without any knowledge of the viscosity. The emitted flux and the total luminosity depend only on the central mass, the accretion rate and the inner radius.

Setting: axisymmetric thin disk around a point mass $M$ with Keplerian angular velocity $\Omega(R) = (GM/R^3)^{1/2}$; surface density $\Sigma(R,t)$, kinematic viscosity $\nu(R)>0$ (for example the prescription $\nu = \alpha c_s H$); steady accretion rate $\dot M>0$; vanishing viscous torque at the inner edge $R_*$; local thermal balance, so each face radiates the energy dissipated beneath it.

**Theorem (Shakura–Sunyaev 1973; Lynden-Bell–Pringle 1974).** The surface density obeys the diffusion equation

$$
\frac{\partial \Sigma}{\partial t} = \frac{3}{R}\frac{\partial}{\partial R}\left[R^{1/2}\frac{\partial}{\partial R}\left(\nu\Sigma R^{1/2}\right)\right].
$$

Every steady solution with zero torque at $R_*$ satisfies

$$
\nu\Sigma = \frac{\dot M}{3\pi}\left[1 - \left(\frac{R_*}{R}\right)^{1/2}\right],
$$

and the dissipation rate per unit area of each face is

$$
D(R) = \frac{3GM\dot M}{8\pi R^3}\left[1 - \left(\frac{R_*}{R}\right)^{1/2}\right].
$$

Consequently the total luminosity of both faces is $L = GM\dot M/(2R_*)$, independent of $\nu$, and for blackbody emission $\sigma T_{\rm eff}^4 = D(R)$, so $T_{\rm eff} \propto R^{-3/4}$ for $R \gg R_*$.

## Depends on

None.

## Proof depends on

None.

## Expansion

1. Write mass and angular-momentum conservation for thin axisymmetric rings, with viscous torque $G(R) = 2\pi R\,\nu\Sigma R^2\,d\Omega/dR$.
2. Eliminate the radial velocity to obtain the diffusion equation for $\Sigma$.
3. Integrate the steady angular-momentum equation with the zero-torque boundary condition to obtain $\nu\Sigma$.
4. Compute the dissipation $D = \frac{1}{2}\nu\Sigma (R\,d\Omega/dR)^2$ per face and substitute.
5. Integrate $2D \cdot 2\pi R$ from $R_*$ to infinity to obtain $L$ and derive the effective-temperature law.

## Sources

- N. I. Shakura and R. A. Sunyaev, "Black holes in binary systems. Observational appearance", Astronomy and Astrophysics 24 (1973), 337–355. Steady thin-disk structure and the $\alpha$ prescription.
- D. Lynden-Bell and J. E. Pringle, "The evolution of viscous discs and the origin of the nebular variables", Monthly Notices of the Royal Astronomical Society 168 (1974), 603–637, doi:10.1093/mnras/168.3.603. Diffusion equation for $\Sigma$.
- J. E. Pringle, "Accretion discs in astrophysics", Annual Review of Astronomy and Astrophysics 19 (1981), 137–162, doi:10.1146/annurev.aa.19.090181.001033. Steady solution and dissipation rate.
