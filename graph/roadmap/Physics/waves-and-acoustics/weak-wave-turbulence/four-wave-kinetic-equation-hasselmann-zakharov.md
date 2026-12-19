# Hasselmann–Zakharov four-wave kinetic equation

For a Hamiltonian wave system whose leading resonant interactions are four-wave quartets (either because the dispersion is of non-decay type, as in deep-water gravity waves, or because the cubic interaction kernel vanishes by symmetry, as in the cubic nonlinear Schrödinger equation), the Hasselmann–Zakharov four-wave kinetic equation governs the evolution of $n(k, t) \ge 0$ via $2 \leftrightarrow 2$ quartets.

Let $d \ge 1$, let $\Omega \subseteq \mathbb{R}^d \setminus \{0\}$ be an open wavevector domain, let $\omega : \Omega \to [0, \infty)$ be a smooth dispersion relation, and let $T^{k k_1}_{k_2 k_3}$ be a measurable four-wave interaction kernel satisfying $T^{k k_1}_{k_2 k_3} = T^{k_1 k}_{k_2 k_3} = T^{k k_1}_{k_3 k_2} = (T^{k_2 k_3}_{k k_1})^*$. For a nonnegative wave-action spectral density $n : \Omega \times [0, T) \to [0, \infty)$, the **four-wave kinetic equation** (Hasselmann–Zakharov equation) is given formally by

$$
\frac{\partial n_k}{\partial t} = \mathrm{St}_4[n]\,(k) := 4\pi \int_{\Omega^3} |T^{k k_1}_{k_2 k_3}|^2 \, \delta(k + k_1 - k_2 - k_3) \, \delta(\omega_k + \omega_1 - \omega_2 - \omega_3) \, \mathcal{N}_4(n_k, n_1, n_2, n_3) \, dk_1 \, dk_2 \, dk_3,
$$

where the polynomial collision factor (well-defined for all $n_j \ge 0$, including zeros) is

$$
\mathcal{N}_4(n_k, n_1, n_2, n_3) := n_1 n_2 n_3 + n_k n_2 n_3 - n_k n_1 n_3 - n_k n_1 n_2.
$$

Eliminating $k_3 = k + k_1 - k_2$ interprets $\delta(\omega_k + \omega_1 - \omega_2 - \omega_{k + k_1 - k_2})\,dk_1\,dk_2$ as a regular surface measure on the four-wave resonant hypersurface wherever $\nabla_{(k_1, k_2)}(\omega_1 - \omega_2 - \omega_{k + k_1 - k_2}) \ne 0$ a.e. (ruling out degenerate cases such as constant dispersion). On the strictly positive region $n > 0$, $\mathcal{N}_4 = n_k n_1 n_2 n_3 (n_k^{-1} + n_1^{-1} - n_2^{-1} - n_3^{-1})$ (in conventions where $H_4$ carries prefactor $1/2$; conventions with prefactor $1/4$ rescale the numerical constant in front of the integral accordingly).

## Depends on

- [Canonical Hamiltonian wave system and interaction kernels](canonical-hamiltonian-wave-system.md)
- [Three-wave and four-wave resonant manifolds](three-wave-and-four-wave-resonant-manifolds.md)

## Proof depends on

None.

## Sources

- K. Hasselmann, *On the non-linear energy transfer in a gravity-wave spectrum. Part 1. General theory*, J. Fluid Mech. 12(4) (1962), 481–500, [DOI:10.1017/s0022112062000373](https://doi.org/10.1017/s0022112062000373).
- V. E. Zakharov, V. S. L'vov, and G. Falkovich, *Kolmogorov Spectra of Turbulence I: Wave Turbulence*, Springer-Verlag (1992), Section 2.1.3, Eq. (2.1.29), pp. 68–71, [DOI:10.1007/978-3-642-50052-7](https://doi.org/10.1007/978-3-642-50052-7).
