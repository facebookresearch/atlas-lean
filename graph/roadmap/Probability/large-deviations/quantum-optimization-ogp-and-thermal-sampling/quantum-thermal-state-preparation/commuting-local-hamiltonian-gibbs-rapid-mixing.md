# Rapid mixing of quantum Gibbs samplers for commuting local Hamiltonians

For commuting local lattice Hamiltonians, a uniformly positive spectral gap of the KMS-reversible local Davies or heat-bath Gibbs sampler is equivalent to uniform exponential clustering of correlations in the Gibbs state, ensuring polynomial-time thermal-state preparation at high temperature.

Let $H_\Lambda = \sum_{x \in \Lambda} h_x$ be a finite-range commuting local Hamiltonian on a $D$-dimensional cubic lattice $\Lambda \subset \mathbb{Z}^D$ with $[h_x, h_y] = 0$ for all $x, y \in \Lambda$, Gibbs state $\sigma_\Lambda = e^{-\beta H_\Lambda} / Z_\Lambda$ at inverse temperature $\beta > 0$, and associated local Davies or heat-bath Gibbs sampler generator $\mathcal{L}_\Lambda = \sum_{x \in \Lambda} \mathcal{L}_x$ satisfying KMS detailed balance with respect to $\sigma_\Lambda$.

1. (Equivalence of uniform spectral gap and correlation clustering, Kastoryano and Brandão 2016, Theorem 1 and Theorems 30–31) For regular lattices $\Lambda$, the local Gibbs sampler family $\{\mathcal{L}_\Lambda\}$ has a uniformly positive spectral gap $\inf_\Lambda \lambda(\mathcal{L}_\Lambda) \ge \gamma > 0$ if and only if the Gibbs states $\{\sigma_\Lambda\}$ satisfy uniform exponential clustering of correlations (a finite correlation length $\xi < \infty$ uniformly over subregions).
2. (High-temperature spectral gap and polynomial-time preparation, Corollary 2) There exists a critical inverse temperature $\beta_c > 0$ depending only on the lattice dimension, interaction range, and local operator norm bound such that for all $\beta < \beta_c$, uniform exponential clustering holds, so $\lambda(\mathcal{L}_\Lambda) = \Omega(1)$ uniformly in $\Lambda$ and the Gibbs state can be prepared in time polynomial in $|\Lambda|$.

## Depends on

- [Davies generator for quantum thermal relaxation](davies-generator-for-thermal-relaxation.md)
- [Quantum spectral gap and chi-square mixing time](quantum-spectral-gap-and-chi-square-mixing.md)
- [Quantum Gibbs-state clustering of correlations and Markov property](quantum-gibbs-state-clustering-and-markov-property.md)

## Proof depends on

- [Davies generator for quantum thermal relaxation](davies-generator-for-thermal-relaxation.md)
- [Quantum spectral gap and chi-square mixing time](quantum-spectral-gap-and-chi-square-mixing.md)
- [Quantum Gibbs-state clustering of correlations and Markov property](quantum-gibbs-state-clustering-and-markov-property.md)

## Expansion

Decompose into: (a) local KMS-reversibility and frustration-free parent-Hamiltonian mapping for the commuting Davies/heat-bath generator; (b) Martingale method (Lu–Yau / Nachtergaele) showing uniform exponential clustering implies a uniform spectral gap (Kastoryano–Brandão, Theorem 30); (c) reverse implication from uniform gap to exponential clustering via the detectability lemma / quasi-adiabatic continuation (Theorem 31); and (d) high-temperature gap via the frustration-free mapping and Knabe's method, yielding polynomial-time preparation (Corollary 2).

## Sources

- M. J. Kastoryano and F. G. S. L. Brandão, *Quantum Gibbs samplers: the commuting case*, Communications in Mathematical Physics 346(3) (2016), 915–957, Theorem 1, Corollary 2, and Theorems 30–31 (arXiv numbering), [DOI:10.1007/s00220-016-2641-8](https://doi.org/10.1007/s00220-016-2641-8), [arXiv:1409.3435](https://arxiv.org/abs/1409.3435).
