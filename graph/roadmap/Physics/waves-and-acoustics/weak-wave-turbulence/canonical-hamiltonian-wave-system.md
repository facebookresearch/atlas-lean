# Canonical Hamiltonian wave system and interaction kernels

A weakly nonlinear dispersive wave system in canonical normal variables $a(k, t) \in \mathbb{C}$ is governed by $\mathrm{i}\partial_t a_k = \delta H / \delta a_k^*$ with quadratic linear energy and homogeneous cubic and quartic interaction Hamiltonians $H_3$ and $H_4$.

Let $d \ge 1$, let $\Omega \subseteq \mathbb{R}^d$ be a wavevector domain (either $\mathbb{R}^d$ with Lebesgue measure $dk$ or a periodic box lattice $(L^{-1}\mathbb{Z})^d$ for $L > 0$ with normalized counting measure), and let $\omega : \Omega \to [0, \infty)$ be a real linear dispersion relation. A **canonical Hamiltonian wave system** for complex normal wave amplitudes $a : \Omega \times I \to \mathbb{C}$ on a time interval $I \subseteq \mathbb{R}$ consists of a real-valued Hamiltonian functional $H[a, a^*] = H_2 + H_3 + H_4 + \cdots$ together with the canonical evolution equation

$$
\mathrm{i}\frac{\partial a_k}{\partial t} = \frac{\delta H}{\delta a_k^*},
$$

where the quadratic part is $H_2 = \int_\Omega \omega(k) |a_k|^2 \, dk$, the cubic three-wave interaction Hamiltonian is

$$
H_3 = \int_{\Omega^3} \left( V^{k}_{12} a_k^* a_{k_1} a_{k_2} + (V^{k}_{12})^* a_k a_{k_1}^* a_{k_2}^* \right) \delta(k - k_1 - k_2) \, dk \, dk_1 \, dk_2 + \frac{1}{3} \int_{\Omega^3} \left( U_{k12} a_k^* a_{k_1}^* a_{k_2}^* + U_{k12}^* a_k a_{k_1} a_{k_2} \right) \delta(k + k_1 + k_2) \, dk \, dk_1 \, dk_2,
$$

and the quartic four-wave interaction Hamiltonian for $2 \leftrightarrow 2$ scattering is

$$
H_4 = \frac{1}{2} \int_{\Omega^4} T^{k k_1}_{k_2 k_3} a_k^* a_{k_1}^* a_{k_2} a_{k_3} \, \delta(k + k_1 - k_2 - k_3) \, dk \, dk_1 \, dk_2 \, dk_3.
$$

Reality of $H$ imposes the conjugate symmetry, and index relabeling permits choosing symmetric kernels satisfying $V^k_{12} = V^k_{21}$, complete permutation symmetry of $U_{k12}$, and $T^{k k_1}_{k_2 k_3} = T^{k_1 k}_{k_2 k_3} = T^{k k_1}_{k_3 k_2} = (T^{k_2 k_3}_{k k_1})^*$. Here $\delta$ denotes the Dirac delta distribution on $\mathbb{R}^d$ (or Kronecker delta on a discrete lattice).

## Depends on

- [Equivalence of Euler–Lagrange and Hamiltonian dynamics](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/variational-mechanics-and-noether-theory/euler-lagrange-hamilton-equivalence.md)

## Proof depends on

None.

## Sources

- V. E. Zakharov, V. S. L'vov, and G. Falkovich, *Kolmogorov Spectra of Turbulence I: Wave Turbulence*, Springer Series in Nonlinear Dynamics, Springer-Verlag (1992), Chapter 1, Sections 1.1–1.2, pp. 13–31, [DOI:10.1007/978-3-642-50052-7](https://doi.org/10.1007/978-3-642-50052-7).
- S. Nazarenko, *Wave Turbulence*, Lecture Notes in Physics 825, Springer-Verlag (2011), Chapter 6 (Wave Turbulence Formalism), pp. 67–105, [DOI:10.1007/978-3-642-15942-8](https://doi.org/10.1007/978-3-642-15942-8).
