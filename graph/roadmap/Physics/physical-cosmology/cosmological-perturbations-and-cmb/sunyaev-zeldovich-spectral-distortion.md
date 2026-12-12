# Sunyaev–Zel'dovich CMB spectral distortion theorem

Inverse Compton scattering of cosmic microwave background photons by hot electrons in a galaxy cluster conserves photon number but shifts photons to higher frequency, producing a universal spectral distortion proportional to the Compton parameter $y$: a decrement $\Delta T/T = -2y$ at low frequency, a null near $217$ GHz and an excess above.

Setting: photon occupation number $n(\nu)$, initially Planckian $n_0(x) = (e^x - 1)^{-1}$ with $x = h\nu/(k_B T_\gamma)$. The photons cross an optically thin cloud ($\tau = \int\sigma_T n_e\, dl \ll 1$) of thermal electrons at rest relative to the radiation, non-relativistic, $\theta_e = k_B T_e/(m_e c^2) \ll 1$, much hotter than the radiation, $T_e \gg T_\gamma$, with scattering in the Thomson regime. The Compton parameter is $y = \int\sigma_T n_e\,\theta_e\, dl$. Photon evolution is governed by the Kompaneets equation, the diffusion approximation of the Boltzmann collision operator for Compton scattering.

**Theorem (Zel'dovich–Sunyaev 1969; Sunyaev–Zel'dovich 1970, 1972).** To first order in $y$ and leading order in $\theta_e$ and $T_\gamma/T_e$, the photons satisfy $\partial_y n = x^{-2}\partial_x(x^4\partial_x n)$, and the emerging distortion is

$$
\Delta n(x) = y\,\frac{x e^x}{(e^x - 1)^2}\Big(x\coth\frac{x}{2} - 4\Big), \qquad \Delta I_\nu = \frac{2(k_B T_\gamma)^3}{(hc)^2}\, y\,\frac{x^4 e^x}{(e^x - 1)^2}\Big(x\coth\frac{x}{2} - 4\Big).
$$

Moreover: photon number is conserved, $\int_0^\infty x^2\Delta n\, dx = 0$; the radiation energy density increases by $\Delta u/u = 4y$; in the Rayleigh–Jeans limit $x \ll 1$, $\Delta T/T_\gamma = -2y$; and $\Delta n$ changes sign exactly once, at the root $x_0 \approx 3.83$ of $x\coth(x/2) = 4$.

## Depends on

- [Boltzmann H-theorem](../../thermodynamics-and-heat-transfer/boltzmann-equation-and-the-h-theorem/boltzmann-h-theorem.md)

## Proof depends on

- [Boltzmann H-theorem](../../thermodynamics-and-heat-transfer/boltzmann-equation-and-the-h-theorem/boltzmann-h-theorem.md)

## Expansion

1. Write the Boltzmann equation for photons scattering off a thermal electron gas and expand the collision integral to second order in the energy transfer, obtaining the Kompaneets equation $\partial_{y} n = x_e^{-2}\partial_{x_e}\big(x_e^4(\partial_{x_e}n + n + n^2)\big)$ with $x_e = h\nu/(k_B T_e)$.
2. Show that for $T_e \gg T_\gamma$ the recoil and stimulated terms are suppressed by $T_\gamma/T_e$, and that the diffusion operator is invariant under the rescaling $x_e \mapsto x$.
3. Apply the operator to $n_0$ to obtain $\Delta n$ to first order in $y$.
4. Integrate by parts to prove number conservation and the energy gain $4y$.
5. Expand for $x \ll 1$ to get the decrement, and use monotonicity of $x\coth(x/2)$ for the unique crossover.

## Sources

- Ya. B. Zel'dovich and R. A. Sunyaev, "The interaction of matter and radiation in a hot-model universe", Astrophysics and Space Science 4 (1969), 301–316. Kompaneets-equation distortions.
- R. A. Sunyaev and Ya. B. Zel'dovich, "Small-scale fluctuations of relic radiation", Astrophysics and Space Science 7 (1970), 3–19. DOI: 10.1007/BF00653471. Distortion by hot gas.
- R. A. Sunyaev and Ya. B. Zel'dovich, "The observations of relic radiation as a test of the nature of X-ray radiation from the clusters of galaxies", Comments on Astrophysics and Space Physics 4 (1972), 173. Cluster decrement.
- A. S. Kompaneets, "The establishment of thermal equilibrium between quanta and electrons", Soviet Physics JETP 4 (1957), 730. Kompaneets equation.
