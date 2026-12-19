# Zakharov conformal transformation of scale-invariant collision integrals

For isotropic homogeneous dispersion relations and interaction kernels, the Zakharov power-law change of variables maps every sub-term of the three-wave and four-wave collision integrals onto the primary resonant sector, factoring out an explicit algebraic zero on power-law spectra.

**Lemma.** Let $d \ge 2$, let $\omega(k) = c|k|^\alpha$ with $c > 0$ and $\alpha > 0$, and consider an isotropic power-law spectrum $n(k) = C |k|^{-\nu}$ with $C > 0$ and $\nu \in \mathbb{R}$.

1. **Three-wave Zakharov transformation:** Suppose $V^k_{12}$ is rotationally invariant and positively homogeneous of degree $\beta \in \mathbb{R}$, meaning $V(\lambda k; \lambda k_1, \lambda k_2) = \lambda^\beta V(k; k_1, k_2)$ for all $\lambda > 0$. If the angle-averaged collision integral $\mathrm{St}_3[n]\,(k)$ converges absolutely, then applying the conformal rescalings $\omega_1' = \omega_k^2 / \omega_1$, $\omega_2' = \omega_k \omega_2 / \omega_1$ (and symmetrically for the third term) reduces $\mathrm{St}_3[n]\,(k)$ to a single integral over the sector $\omega_1 + \omega_2 = \omega_k$ carrying the factor

    $$
    1 - \left(\frac{\omega_1}{\omega_k}\right)^{x_3(\nu)} - \left(\frac{\omega_2}{\omega_k}\right)^{x_3(\nu)}, \qquad x_3(\nu) := \frac{2\nu - 2\beta - 2d}{\alpha} + 1.
    $$

2. **Four-wave Zakharov transformation:** Suppose $T^{k k_1}_{k_2 k_3}$ is rotationally invariant and positively homogeneous of degree $\gamma \in \mathbb{R}$. If $\mathrm{St}_4[n]\,(k)$ converges absolutely, then applying the three Zakharov inversions mapping $\omega_1$, $\omega_2$, and $\omega_3$ to $\omega_k$ factors $\mathrm{St}_4[n]\,(k)$ on the resonant manifold $\omega_k + \omega_1 = \omega_2 + \omega_3$ by

    $$
    1 + \left(\frac{\omega_1}{\omega_k}\right)^{x_4(\nu)} - \left(\frac{\omega_2}{\omega_k}\right)^{x_4(\nu)} - \left(\frac{\omega_3}{\omega_k}\right)^{x_4(\nu)}, \qquad x_4(\nu) := \frac{3\nu - 2\gamma - 3d}{\alpha} + 1.
    $$

In both cases the factor vanishes identically on the resonant manifold when $x = 1$ (and, for four waves, also when $x = 0$).

## Depends on

- [Three-wave kinetic equation](three-wave-kinetic-equation.md)
- [Hasselmann–Zakharov four-wave kinetic equation](four-wave-kinetic-equation-hasselmann-zakharov.md)

## Proof depends on

- [Three-wave kinetic equation](three-wave-kinetic-equation.md)
- [Hasselmann–Zakharov four-wave kinetic equation](four-wave-kinetic-equation-hasselmann-zakharov.md)

## Sources

- V. E. Zakharov, V. S. L'vov, and G. Falkovich, *Kolmogorov Spectra of Turbulence I: Wave Turbulence*, Springer-Verlag (1992), Section 3.1.2–3.1.3, pp. 86–96, [DOI:10.1007/978-3-642-50052-7](https://doi.org/10.1007/978-3-642-50052-7).
- S. Nazarenko, *Wave Turbulence*, Lecture Notes in Physics 825, Springer-Verlag (2011), Chapter 9 (Steady State and Evolving Solutions for the Wave Spectrum), pp. 133–161, [DOI:10.1007/978-3-642-15942-8](https://doi.org/10.1007/978-3-642-15942-8).
