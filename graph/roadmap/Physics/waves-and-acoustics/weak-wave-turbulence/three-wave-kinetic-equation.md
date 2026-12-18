# Three-wave kinetic equation

For a decay-type Hamiltonian wave system with cubic interaction kernel $V^k_{12}$, Zakharov's three-wave kinetic equation governs the slow evolution of the wave-action spectral density $n(k, t) \ge 0$ over resonant triads.

Let $d \ge 1$, let $\omega : \mathbb{R}^d \setminus \{0\} \to (0, \infty)$ be a decay-type dispersion relation, and let $V^k_{12} = V(k; k_1, k_2)$ be a measurable three-wave interaction kernel symmetric in $(k_1, k_2)$. For a nonnegative wave-action spectral density $n : (\mathbb{R}^d \setminus \{0\}) \times [0, T) \to [0, \infty)$, the **three-wave kinetic equation** is

$$
\frac{\partial n_k}{\partial t} = \mathrm{St}_3[n]\,(k) := \int_{(\mathbb{R}^d)^2} \left( \mathcal{R}_{k; 12} - \mathcal{R}_{1; k2} - \mathcal{R}_{2; 1k} \right) dk_1 \, dk_2,
$$

where the elementary triad transfer kernel is

$$
\mathcal{R}_{k; 12} := 4\pi |V^k_{12}|^2 \, \delta(k - k_1 - k_2) \, \delta(\omega_k - \omega_{k_1} - \omega_{k_2}) \left( n_{k_1} n_{k_2} - n_k n_{k_1} - n_k n_{k_2} \right),
$$

with shorthand $\omega_j = \omega(k_j)$ and $n_j = n(k_j, t)$. The three terms inside $\mathrm{St}_3[n]\,(k)$ correspond to the three distinct roles a wavevector $k$ can play in a resonant triad $(k_a, k_b, k_c) \in \mathcal{R}_3(\omega)$ with $k_a + k_b = k_c$.

## Depends on

- [Canonical Hamiltonian wave system and interaction kernels](canonical-hamiltonian-wave-system.md)
- [Three-wave and four-wave resonant manifolds](three-wave-and-four-wave-resonant-manifolds.md)

## Proof depends on

None.

## Sources

- V. E. Zakharov, V. S. L'vov, and G. Falkovich, *Kolmogorov Spectra of Turbulence I: Wave Turbulence*, Springer-Verlag (1992), Section 2.1.3, Eq. (2.1.12), pp. 62–66, [DOI:10.1007/978-3-642-50052-7](https://doi.org/10.1007/978-3-642-50052-7).
- S. Nazarenko, *Wave Turbulence*, Lecture Notes in Physics 825, Springer-Verlag (2011), Chapter 6, Section 6.7, pp. 113–117, [DOI:10.1007/978-3-642-15942-8](https://doi.org/10.1007/978-3-642-15942-8).
