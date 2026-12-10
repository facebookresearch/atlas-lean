# Kastoryano–Brandão rapid mixing for commuting local quantum Gibbs samplers

For a commuting local Hamiltonian on a $D$-dimensional lattice, the Davies quantum Gibbs sampler has a system-size-independent positive spectral gap if and only if the Gibbs state satisfies strong spatial decay of correlations, implying efficient thermal-state preparation.

Let $H = \sum_{X} h_X$ be a finite-range, bounded-strength, **commuting** local Hamiltonian ($[h_X, h_Y] = 0$ for all $X, Y$) on a finite box $\Lambda \subset \mathbb{Z}^D$ with Gibbs state $\sigma_\beta = e^{-\beta H} / Z(\beta)$ at inverse temperature $\beta > 0$, and let $\mathcal{L}_\Lambda = \sum_{x \in \Lambda} \mathcal{L}_x$ be the local Davies (or Heat-Bath) quantum Gibbs generator satisfying GNS detailed balance for $\sigma_\beta$.

1. (Equivalence of uniform spectral gap and correlation clustering) The family of generators $(\mathcal{L}_\Lambda)_\Lambda$ admits a uniformly positive spectral gap $\inf_\Lambda \lambda(\mathcal{L}_\Lambda) > 0$ (independent of $|\Lambda|$) if and only if the Gibbs state $\sigma_\beta$ satisfies a uniform strong spatial clustering condition on conditional expectations across regions.
2. (High-temperature regime) Above an explicit critical temperature (i.e., for $\beta < \beta_c$ depending only on lattice dimension $D$, interaction range, and $\|h_X\|$), strong clustering holds, so $\lambda(\mathcal{L}_\Lambda) = \Omega(1)$ and the Gibbs sampler mixes in time $t_{\mathrm{mix}}(\varepsilon) = O(|\Lambda| + \log(1/\varepsilon))$.

## Depends on

- [Davies weak-coupling thermal generator](davies-generator-for-thermal-relaxation.md)
- [Quantum spectral gap and chi-square mixing time bound](quantum-spectral-gap-and-chi-square-mixing.md)
- [High-temperature quantum Gibbs clustering and approximate Markov property](quantum-gibbs-state-clustering-and-markov-property.md)
- [Finite-range and exponentially decaying quantum lattice spin systems](../../../../QuantumInformation/quantum-states-distances-and-entropy/lieb-robinson-bounds-and-area-laws/finite-range-quantum-lattice-spin-system.md)

## Proof depends on

- [Davies weak-coupling thermal generator](davies-generator-for-thermal-relaxation.md)
- [Quantum spectral gap and chi-square mixing time bound](quantum-spectral-gap-and-chi-square-mixing.md)
- [High-temperature quantum Gibbs clustering and approximate Markov property](quantum-gibbs-state-clustering-and-markov-property.md)

## Expansion

Decompose into: (a) local conditional expectations $E_A$ onto fixed-point algebras of commuting local Davies generators; (b) quantum Martinelli–Olivieri martingale-method induction relating global spectral gap to overlap norms $\|E_A E_B - E_{A \cup B}\|$ of overlapping blocks; (c) proof that strong clustering bounds those overlap norms exponentially in region separation; and (d) high-temperature cluster expansion verifying strong clustering for $\beta < \beta_c$.

## Sources

- M. J. Kastoryano and F. G. S. L. Brandão, *Quantum Gibbs samplers: the commuting case*, Communications in Mathematical Physics 344(3) (2016), 915–957, Theorems 2 and 11, [DOI:10.1007/s00220-016-2641-8](https://doi.org/10.1007/s00220-016-2641-8).
