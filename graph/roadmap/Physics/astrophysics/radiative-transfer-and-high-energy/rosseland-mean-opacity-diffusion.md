# Rosseland mean opacity radiative diffusion

Deep inside an optically thick medium in local thermodynamic equilibrium, radiation diffuses: the specific intensity is the Planck function plus a small anisotropic correction proportional to the temperature gradient. Summing over frequency, the radiative flux obeys a diffusion law whose effective opacity is the Rosseland mean, a harmonic mean weighted by the temperature derivative of the Planck function.

Setting: static medium with density $\rho$ and temperature $T(z)$ in plane-parallel geometry; frequency-dependent absorption coefficient $\kappa_\nu>0$ per unit mass; local thermodynamic equilibrium with Planck function $B_\nu(T)$; transfer equation $\mu\,\partial_z I_\nu = \kappa_\nu\rho\,(B_\nu - I_\nu)$; small parameter $\epsilon$, the ratio of the photon mean free path $(\kappa_\nu\rho)^{-1}$ to the temperature scale height, uniformly in $\nu$; $\sigma$ is the Stefan–Boltzmann constant.

**Theorem (Rosseland 1924).** To first order in $\epsilon$,

$$
I_\nu(z,\mu) = B_\nu(T) - \frac{\mu}{\kappa_\nu\rho}\frac{\partial B_\nu}{\partial T}\frac{dT}{dz} + O(\epsilon^2),
$$

and the total flux is

$$
F = -\frac{16\sigma T^3}{3\kappa_R\rho}\frac{dT}{dz}, \qquad \frac{1}{\kappa_R} = \frac{\int_0^\infty \kappa_\nu^{-1}\,\partial_T B_\nu\,d\nu}{\int_0^\infty \partial_T B_\nu\,d\nu}, \qquad \int_0^\infty \partial_T B_\nu\,d\nu = \frac{4\sigma T^3}{\pi}.
$$

The Rosseland mean is the unique frequency-independent opacity for which the gray diffusion law reproduces the exact first-order flux for every temperature gradient.

## Depends on

None.

## Proof depends on

None.

## Expansion

1. Nondimensionalize the transfer equation with the mean free path and scale height and set up the Chapman–Enskog-type expansion $I_\nu = I_\nu^{(0)} + \epsilon I_\nu^{(1)} + \cdots$.
2. Solve order by order: $I_\nu^{(0)} = B_\nu$ and $I_\nu^{(1)}$ proportional to $\mu\,\partial_z B_\nu$.
3. Compute the monochromatic flux $F_\nu = 2\pi\int_{-1}^1 I_\nu\mu\,d\mu = -\frac{4\pi}{3\kappa_\nu\rho}\partial_z B_\nu$.
4. Integrate over frequency and evaluate $\int \partial_T B_\nu\,d\nu$ from the Stefan–Boltzmann law.
5. Prove the uniqueness characterization and the harmonic–arithmetic mean inequality $\kappa_R \le \int_0^\infty \kappa_\nu\,\partial_T B_\nu\,d\nu \big/ \int_0^\infty \partial_T B_\nu\,d\nu$ (same weight; the comparison with the Planck mean can fail in either direction).

## Sources

- S. Rosseland, "Note on the absorption of radiation within a star", Monthly Notices of the Royal Astronomical Society 84 (1924), 525–528, doi:10.1093/mnras/84.7.525. Definition of the mean opacity for radiative diffusion.
- G. B. Rybicki and A. P. Lightman, Radiative Processes in Astrophysics, Wiley, New York, 1979, ISBN 0-471-82759-2. Chapter 1, radiative diffusion and the Rosseland approximation.
