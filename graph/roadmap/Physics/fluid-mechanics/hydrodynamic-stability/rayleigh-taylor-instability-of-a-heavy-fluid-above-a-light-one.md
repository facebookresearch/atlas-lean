# Rayleigh–Taylor instability of a heavy fluid above a light one

When, under uniform downward gravity, a heavier inviscid incompressible fluid rests on a lighter one, each filling a half-space, across a flat interface with surface tension, the linearized theory of irrotational disturbances decaying away from the interface has growing normal modes for every wavelength longer than a cutoff set by gravity and surface tension, and the growth rate is largest at one intermediate wavenumber.

Let $\rho_1 > \rho_2 > 0$, $g > 0$ and $\gamma > 0$. Consider the linearized problem of [Kelvin–Helmholtz instability of a vortex sheet](../rotational-fluid-motion/kelvin-helmholtz-instability-of-a-vortex-sheet.md) with both layers at rest, $U_1 = U_2 = 0$: fluid 1, of density $\rho_1$, fills $z > 0$ above fluid 2, of density $\rho_2$, in $z < 0$; gravity is $-g e_z$; and the interface $z = 0$ carries surface tension $\gamma$. For a wavenumber $k > 0$ and $\omega \in \mathbb C$, write $E = e^{i(kx - \omega t)}$, and call a solution $\eta = \eta_0 E$, $\phi_1 = A_1e^{-kz}E$, $\phi_2 = A_2e^{kz}E$ of that problem with $\eta_0 \neq 0$ a normal mode of wavenumber $k$ and frequency $\omega$. Put

$$k_c = \sqrt{\frac{g(\rho_1 - \rho_2)}{\gamma}} .$$

Then:

1. A normal mode of wavenumber $k$ and frequency $\omega$ exists if and only if

    $$(\rho_1 + \rho_2)\,\omega^2 = \gamma k^3 - gk(\rho_1 - \rho_2) .$$

2. A normal mode of wavenumber $k$ with $\operatorname{Im}\omega > 0$, which grows exponentially in time, exists if and only if $k < k_c$. Its frequency is then $\omega = i\sigma(k)$, with growth rate

    $$\sigma(k) = \sqrt{\frac{gk(\rho_1 - \rho_2) - \gamma k^3}{\rho_1 + \rho_2}} .$$

3. On $0 < k < k_c$ the growth rate $\sigma$ has exactly one maximum, attained at $k = k_c/\sqrt 3$, that is, where $3\gamma k^2 = g(\rho_1 - \rho_2)$.

## Depends on

- [Kelvin–Helmholtz instability of a vortex sheet](../rotational-fluid-motion/kelvin-helmholtz-instability-of-a-vortex-sheet.md)

## Proof depends on

- [Kelvin–Helmholtz instability of a vortex sheet](../rotational-fluid-motion/kelvin-helmholtz-instability-of-a-vortex-sheet.md)

## Remarks

The source's claims beyond the statement above. The source writes the cutoff through the capillary length $\ell_c = 1/k_c$ and takes the fastest-growing mode as setting the scale of the disturbance through which the upper layer starts to fall into the lower one (Section 5.1.4, p. 191). It credits Taylor with the observation that, by the equivalence principle, the analysis is unchanged when gravity is replaced by a uniform acceleration of the fluids whose effective gravity in their frame points, as gravity does here, from the heavier layer toward the lighter one; the source pictures this as the heavier fluid being driven through the lighter one, and calls it the more common situation (p. 191).

## Sources

- D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, PDF version dated 10 June 2026, Section 5.1.4, "The Rayleigh-Taylor Instability", the dispersion relation with $U_1 = U_2 = 0$, the unstable band and the most unstable mode, pp. 190–191, where p. 191 extends the single-density capillary length of Eq. (4.23) to two densities; [lecture notes (PDF)](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf).
