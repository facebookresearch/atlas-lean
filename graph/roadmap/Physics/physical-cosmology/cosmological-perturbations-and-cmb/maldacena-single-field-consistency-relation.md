# Maldacena's single-field inflationary consistency relation

In any single-clock inflationary model, the squeezed limit of the primordial three-point function of the curvature perturbation is fixed by the tilt of the power spectrum: $B \to (1 - n_s)P(k_1)P(k_3)$.

Setting: units $c = \hbar = 8\pi G = 1$. Inflation is driven by a single field (canonical slow-roll for the explicit computation; any single-clock model with an attractor background and Bunch–Davies initial state for the general argument). In comoving gauge $\delta\phi = 0$ the spatial metric is $h_{ij} = a^2 e^{2\zeta}(e^{\gamma})_{ij}$ with $\gamma_{ij}$ transverse traceless; at linear order $\zeta = -\mathcal{R}$ in the conventions of the Mukhanov–Sasaki page. Late-time correlators of the frozen superhorizon $\zeta$ define

$$
\langle\zeta_{\boldsymbol k_1}\zeta_{\boldsymbol k_2}\rangle = (2\pi)^3\delta^3(\boldsymbol k_1 + \boldsymbol k_2)P(k_1), \qquad \langle\zeta_{\boldsymbol k_1}\zeta_{\boldsymbol k_2}\zeta_{\boldsymbol k_3}\rangle = (2\pi)^3\delta^3(\boldsymbol k_1 + \boldsymbol k_2 + \boldsymbol k_3)B(k_1,k_2,k_3),
$$

and $n_s - 1 = d\ln\big(k^3P(k)\big)/d\ln k$.

**Theorem (Maldacena 2003; Creminelli–Zaldarriaga 2004).** In the squeezed limit $k_1 \to 0$ with $\boldsymbol k_2 \to -\boldsymbol k_3$,

$$
\lim_{k_1 \to 0}\frac{B(k_1,k_2,k_3)}{P(k_1)P(k_3)} = -\big(n_s(k_3) - 1\big).
$$

Maldacena derived the full tree-level bispectrum of canonical slow-roll inflation from the cubic action and verified this limit; Creminelli and Zaldarriaga proved it for every single-clock model, to all orders in slow roll, assuming the long mode exits the horizon long before the short modes.

## Depends on

- [Mukhanov–Sasaki equation and superhorizon conservation of comoving curvature](mukhanov-sasaki-and-superhorizon-conservation.md)
- [Slow-roll scalar field cosmology](../expanding-universe/slow-roll-scalar-field-cosmology.md)

## Proof depends on

- [Mukhanov–Sasaki equation and superhorizon conservation of comoving curvature](mukhanov-sasaki-and-superhorizon-conservation.md)
- [Weinberg's adiabatic modes theorem](weinberg-adiabatic-modes-theorem.md)

## Expansion

1. Write the action in ADM form, fix comoving gauge and solve the constraints to second order in $\zeta$.
2. Derive the cubic action for $\zeta$, simplify it by integrations by parts and a field redefinition, and compute the tree-level three-point function with the in-in formalism and Bunch–Davies mode functions.
3. Take the squeezed limit of the explicit result and compare with the tilt at leading order in slow roll.
4. General argument: a long mode that has frozen outside the horizon acts on short modes as the rescaling $\boldsymbol x \mapsto e^{\zeta_L}\boldsymbol x$ of spatial coordinates, a residual gauge mode of adiabatic type.
5. Compute the short-scale two-point function in the presence of the long mode to first order in $\zeta_L$, and correlate with $\zeta_L$ to obtain the limit.

## Sources

- J. Maldacena, "Non-Gaussian features of primordial fluctuations in single field inflationary models", Journal of High Energy Physics 05 (2003), 013. DOI: 10.1088/1126-6708/2003/05/013. Cubic action, bispectrum and consistency check.
- P. Creminelli and M. Zaldarriaga, "Single field consistency relation for the 3-point function", Journal of Cosmology and Astroparticle Physics 10 (2004), 006. DOI: 10.1088/1475-7516/2004/10/006. General proof.
