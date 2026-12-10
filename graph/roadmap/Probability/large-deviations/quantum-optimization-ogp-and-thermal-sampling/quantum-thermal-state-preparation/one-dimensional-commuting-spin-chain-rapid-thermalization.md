# Rapid thermalization of 1D commuting quantum spin chains at all temperatures

For any one-dimensional short-range translation-invariant commuting quantum spin-chain Hamiltonian at any inverse temperature $\beta > 0$, the Davies semigroup satisfies a modified logarithmic Sobolev inequality with constant $\alpha_n = \Omega((\ln n)^{-1})$ and mixes rapidly in time $t_{\mathrm{mix}}(\varepsilon) \le O\bigl((\ln(1/\varepsilon) + \ln n) / \alpha_n\bigr)$.

Let $H_\Lambda = \sum_{i} h_i$ be a one-dimensional, short-range, translation-invariant, commuting local Hamiltonian on a spin chain $\Lambda$ of length $n$, let $\sigma_\Lambda = e^{-\beta H_\Lambda} / Z_\Lambda$ be its Gibbs state at any inverse temperature $\beta > 0$, and let $(e^{t \mathcal{L}_\Lambda^D})_{t \ge 0}$ be the associated Davies quantum Markov semigroup (with Schrödinger dual $e^{t \mathcal{L}_\Lambda^{D*}}$).

1. (Modified logarithmic Sobolev inequality, Bardet, Capel, Gao, Lucia, Pérez-García, and Rouzé 2023/2024, Theorem 1.1, Eq. (4)) For any inverse temperature $\beta > 0$ and all states $\rho \in \mathcal{D}(\mathcal{H}_\Lambda)$,

$$
D\bigl(e^{t \mathcal{L}_\Lambda^{D*}}(\rho) \,\|\, \sigma_\Lambda\bigr) \le e^{-4 \alpha_n t} \, D(\rho \,\|\, \sigma_\Lambda),
$$

where the MLSI constant satisfies $\alpha_n = \Omega\bigl((\ln n)^{-1}\bigr)$ and scales exponentially with $\beta$.

2. (Rapid mixing, Corollary 1.2) For any $\beta > 0$ and $\varepsilon \in (0, 1)$, the trace-distance mixing time $t_{\mathrm{mix}}(\varepsilon)$ of $(e^{t \mathcal{L}_\Lambda^D})_{t \ge 0}$ satisfies

$$
t_{\mathrm{mix}}(\varepsilon) \le O\!\left(\frac{\ln(1/\varepsilon) + \ln n}{\alpha_n}\right).
$$

## Depends on

- [Davies generator for quantum thermal relaxation](davies-generator-for-thermal-relaxation.md)
- [Quantum modified logarithmic Sobolev inequality and rapid mixing](quantum-modified-log-sobolev-inequality-mixing.md)
- [Quantum Gibbs-state clustering of correlations and Markov property](quantum-gibbs-state-clustering-and-markov-property.md)

## Proof depends on

- [Davies generator for quantum thermal relaxation](davies-generator-for-thermal-relaxation.md)
- [Quantum modified logarithmic Sobolev inequality and rapid mixing](quantum-modified-log-sobolev-inequality-mixing.md)
- [Quantum Gibbs-state clustering of correlations and Markov property](quantum-gibbs-state-clustering-and-markov-property.md)

## Expansion

Decompose into: (a) quasi-factorization of quantum relative entropy for 1D commuting Gibbs states using correlation clustering; (b) complete modified logarithmic Sobolev inequality (CLSI) via the operator-space structure of amalgamated $L_p$ spaces; (c) geometric recursion over overlapping intervals yielding $\alpha_n = \Omega((\ln n)^{-1})$ at any $\beta > 0$ (Theorem 1.1); and (d) the Pinsker-inequality rapid-mixing bound $t_{\mathrm{mix}}(\varepsilon) \le O((\ln(1/\varepsilon) + \ln n) / \alpha_n)$ (Corollary 1.2).

## Sources

- I. Bardet, Á. Capel, L. Gao, A. Lucia, D. Pérez-García, and C. Rouzé, *Rapid thermalization of spin chain commuting Hamiltonians*, Physical Review Letters 130(6) (2023), 060401, [DOI:10.1103/PhysRevLett.130.060401](https://doi.org/10.1103/PhysRevLett.130.060401), and *Entropy decay for Davies semigroups of a one dimensional quantum lattice*, Communications in Mathematical Physics 405 (2024), 42, Theorem 1.1 and Corollary 1.2, [DOI:10.1007/s00220-023-04905-4](https://doi.org/10.1007/s00220-023-04905-4), [arXiv:2112.00601](https://arxiv.org/abs/2112.00601).
