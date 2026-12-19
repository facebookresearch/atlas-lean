# Dyson's N^(7/5) instability of charged bosonic matter

Without the Pauli exclusion principle, a neutral two-component Coulomb gas of $N$ positively charged and $N$ negatively charged bosons has ground-state energy $E_0^{\mathrm{Bose}}(N) \le -c N^{7/5}$, so its energy per particle is unbounded below.

Consider a neutral system of $N$ mobile bosons of charge $+1$ and mass $m_+$ and $N$ mobile bosons of charge $-1$ and mass $m_-$ in $\mathbb{R}^3$, with Hamiltonian (in units $\hbar = 1$, $e = 1$)

$$
H_N^{\mathrm{Bose}} = -\frac{1}{2m_+} \sum_{i=1}^{N} \Delta_{x_i} - \frac{1}{2m_-} \sum_{j=1}^{N} \Delta_{y_j} + \sum_{i < i'} \frac{1}{|x_i - x_{i'}|} + \sum_{j < j'} \frac{1}{|y_j - y_{j'}|} - \sum_{i, j=1}^{N} \frac{1}{|x_i - y_j|}
$$

acting on the two-species bosonic Hilbert space $L^2_{\mathrm{sym}}(\mathbb{R}^{3N})^{\otimes 2}$. (For $N$ negative bosons and $K = N$ static nuclei of charge $+1$, the instability is even more severe: $E_0 \le -c N^{5/3}$.)

**Theorem (Dyson, 1967; Conlon–Lieb–Yau, 1988).** There exist constants $0 < c_1 \le c_2 < \infty$ depending only on $(m_+, m_-)$ such that for all $N \ge 1$, the bosonic ground-state energy $E_0^{\mathrm{Bose}}(N)$ (infimum of $\langle \psi, H_N^{\mathrm{Bose}} \psi \rangle$ over unit vectors $\psi$) satisfies

$$
-c_2\, N^{7/5} \le E_0^{\mathrm{Bose}}(N) \le -c_1\, N^{7/5}.
$$

In particular $E_0^{\mathrm{Bose}}(N)/N \to -\infty$: the energy per particle diverges like $-N^{2/5}$ as $N \to \infty$, demonstrating that the Pauli exclusion principle is mathematically necessary for the thermodynamic stability of bulk matter.

## Depends on

- [Bose enhancement for symmetrized products](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/identical-particles/bose-enhancement-for-symmetrized-products.md): symmetric bosonic tensor-product space permitting macroscopic ground-state occupancy

## Background

- [Stability of matter of the first and second kind](stability-of-first-and-second-kind.md): the fermionic notion of stability of the second kind that this instability contrasts with

## Proof depends on

- [Coulomb–Yukawa comparison with a localization cutoff](coulomb-yukawa-comparison-with-localization-cutoff.md)
- [Low-occupancy box estimate for charged bosons](low-occupancy-box-estimate-for-charged-bosons.md)

## Expansion

The lower-bound argument uses a Coulomb–Yukawa comparison to control the electrostatic cost of localization and a separate estimate to bound the energy loss from boxes with few particles. Develop the averaged kinetic localization bound and the sharp estimate for boxes with many particles, then combine the bounds and extend the equal-mass, large-particle-number result to arbitrary positive masses and all particle numbers. For the upper bounds, develop Dyson's paired trial state for mobile charges and the product trial state for static nuclei.

## Sources

- F. J. Dyson, "Ground-state energy of a finite system of charged particles", *Journal of Mathematical Physics* 8 (1967), 1538–1545, [doi:10.1063/1.1705389](https://doi.org/10.1063/1.1705389).
- J. G. Conlon, E. H. Lieb, and H.-T. Yau, "The $N^{7/5}$ law for charged bosons", *Communications in Mathematical Physics* 116 (1988), 417–448, Theorem 1.2, [doi:10.1007/BF01229202](https://doi.org/10.1007/BF01229202).
- E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University Press, 2010, Chapter 7, §7.6 (Instability for Bosons), [doi:10.1017/CBO9780511819681](https://doi.org/10.1017/CBO9780511819681).
