# All-temperature rapid thermalization of 1D commuting quantum spin chains

Every finite-range, translation-invariant commuting local Hamiltonian on a one-dimensional spin chain satisfies a modified logarithmic Sobolev inequality with constant $\Omega_\beta(1/\log N)$ at all positive temperatures, yielding $O_\beta(\log^2 N)$ rapid thermalization.

Let $H = \sum_{x} h_x$ be a finite-range, bounded-strength, **translation-invariant** commuting local Hamiltonian on a one-dimensional spin chain $\Lambda = \{1, \dots, N\}$ ($N \ge 2$), and fix any finite inverse temperature $\beta \in (0, \infty)$ (no high-temperature restriction). Let $\mathcal{L}_D^{(\Lambda)}$ be the local Davies quantum Gibbs generator for $\sigma_\beta = e^{-\beta H} / Z(\beta)$ with strictly positive bath spectral densities on all Bohr frequencies.

Then the modified logarithmic Sobolev constant of $\mathcal{L}_D^{(\Lambda)}$ satisfies $\alpha_1(\Lambda, \beta) \ge c(\beta) / \log N$ for a strictly positive constant $c(\beta) > 0$ independent of $N$ (via a logarithmic-overhead quantum Holley–Stroock perturbation bound). Consequently, for every initial state $\rho$ on $\Lambda$ and every $\varepsilon \in (0, 1)$, the trace-distance mixing time satisfies

$$
t_{\mathrm{mix}}(\varepsilon) = O_\beta\!\left(\log N \cdot \log \frac{N}{\varepsilon^2}\right).
$$

## Depends on

- [Davies weak-coupling thermal generator](davies-generator-for-thermal-relaxation.md)
- [Quantum modified logarithmic Sobolev inequality and rapid mixing](quantum-modified-log-sobolev-inequality-mixing.md)
- [Kastoryano–Brandão rapid mixing for commuting local quantum Gibbs samplers](commuting-local-hamiltonian-gibbs-rapid-mixing.md)

## Proof depends on

- [Quantum modified logarithmic Sobolev inequality and rapid mixing](quantum-modified-log-sobolev-inequality-mixing.md)
- [Kastoryano–Brandão rapid mixing for commuting local quantum Gibbs samplers](commuting-local-hamiltonian-gibbs-rapid-mixing.md)
- [High-temperature quantum Gibbs clustering and approximate Markov property](quantum-gibbs-state-clustering-and-markov-property.md)

## Expansion

Decompose into: (a) quasi-factorization of quantum relative entropy across overlapping intervals $A, B$ with multiplicative error controlled by a conditional-expectation mixing coefficient; (b) Araki's 1D transfer-operator exponential decay of correlations at every $\beta > 0$ under translation invariance; (c) complete logarithmic Sobolev inequality (CLSI) on finite blocks via conditional expectations; and (d) multiscale block-decimation induction yielding the $\Omega_\beta(1 / \log N)$ MLSI constant and $O_\beta(\log N \log(N/\varepsilon^2))$ rapid mixing.

## Sources

- I. Bardet, Á. Capel, L. Gao, A. Lucia, D. Pérez-García, and C. Rouzé, *Rapid thermalization of spin chain commuting Hamiltonians*, Physical Review Letters 130(6) (2023), 060401, Theorem 1, [DOI:10.1103/PhysRevLett.130.060401](https://doi.org/10.1103/PhysRevLett.130.060401).
- I. Bardet, Á. Capel, L. Gao, A. Lucia, D. Pérez-García, and C. Rouzé, *Entropy decay for Davies semigroups of a one dimensional quantum lattice*, Communications in Mathematical Physics 405 (2024), 42, [DOI:10.1007/s00220-023-04869-5](https://doi.org/10.1007/s00220-023-04869-5).
