# Oliveira–Terhal: 2-local qubit Hamiltonians on the square lattice are QMA-complete

Oliveira and Terhal proved, with perturbative gadgets, that the local Hamiltonian problem stays QMA-complete for 2-local qubit Hamiltonians with Pauli interactions on a subgraph of the square lattice, and, using a separate adiabatic construction, that such lattices support universal adiabatic computation.

**Theorem (Oliveira–Terhal, 2008).** (a) Consider $n$-qubit Hamiltonians $H = \sum_{\{u,v\} \in E} \alpha_{uv} P_u \otimes P'_v + \sum_{v \in V} H_v$, where $(V, E)$ is a subgraph of the two-dimensional square lattice, each $P_u, P'_v \in \{X, Y, Z\}$ is a Pauli matrix, $\alpha_{uv} \in \mathbb{R}$, each $H_v$ is a single-qubit Hermitian term, all coefficients have magnitude $\mathrm{poly}(n)$ and $\mathrm{poly}(n)$ bits, and thresholds $a < b$ satisfy $b - a \ge 1/\mathrm{poly}(n)$. Deciding whether the ground energy of $H$ is at most $a$ or at least $b$ (promised one holds) is $\mathrm{QMA}$-complete. (b) There is a classical polynomial-time map sending the description of a quantum circuit $Q$ with $n$ qubits and $T$ gates to Hamiltonians $H_0, \dots, H_p$, with $p$ a constant independent of $Q$, each a 2-local nearest-neighbour Hamiltonian on the same $N = \mathrm{poly}(n, T)$ qubits of the square lattice with $\|H_i\| \le \mathrm{poly}(n, T)$, such that $H(s) = \sum_{i=0}^{p} s^i H_i$ ($s \in [0, 1]$) has a spectral gap above its ground state of at least $1/\mathrm{poly}(n, T)$ for all $s$, the ground state of $H(0)$ is $|0\rangle^{\otimes N}$, and the ground state of $H(1)$ encodes the output of $Q$ on $|0\rangle^{\otimes n}$. Consequently adiabatic evolution along $H(s)$ simulates $Q$ in time $\mathrm{poly}(n, T)$.

## Expansion

For (a), the proof starts from a $\mathrm{QMA}$-complete 5-local history-state Hamiltonian on a spatially sparse hypergraph and applies mediator-qubit perturbative gadgets: gadgets reduce $k$-local terms to 2-local ones, subdivision gadgets turn long-range 2-local terms into chains of nearest-neighbour terms, and fork and crossing gadgets handle high-degree vertices and crossings, first giving a planar graph of maximum Pauli degree $3$ and then a subgraph of the square lattice. Each gadget reproduces the target low-energy spectrum to inverse-polynomial accuracy at second or third order of perturbation theory, controlled by a Kempe–Kitaev–Regev-type self-energy bound. Part (b) does not follow from the static result: $\mathrm{QMA}$-completeness of ground energies says nothing about gaps along a path. Instead it starts from the Aharonov et al. adiabatic construction for six-dimensional particles on a 2D lattice, which has an inverse-polynomial gap along its path, embeds each particle in three qubits, and applies the same gadgets to the resulting path; the gadgets preserve an inverse-polynomial gap and polynomially bounded derivatives of $H(s)$, so the adiabatic theorem gives polynomial running time.

Key unstated prerequisites needed before this node is ready for formalization:

- The 2-local Hamiltonian problem and its QMA-completeness, and the 5-local history-state construction on a spatially sparse hypergraph.
- Perturbation theory for low-energy subspaces (projection lemma, self-energy expansions) and the subdivision, fork and crossing gadgets with their error analysis.
- The Aharonov et al. universal adiabatic construction on a 2D lattice of six-dimensional particles and its spectral gap bound.

## Depends on

- [The 2-local Hamiltonian problem is QMA-complete](../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/local-hamiltonian-qma-complete.md)

## Proof depends on

- [The 2-local Hamiltonian problem is QMA-complete](../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/local-hamiltonian-qma-complete.md)
- [Rigorous quantum adiabatic theorem and inverse-gap-squared scaling](../../quantum-operations/quantum-walks-linear-systems-and-adiabatic-evolution/rigorous-quantum-adiabatic-theorem-and-gap-scaling.md)

## Sources

- R. Oliveira and B. M. Terhal, “The complexity of quantum spin systems on a two-dimensional square lattice”, *Quantum Information and Computation* 8(10) (2008), 900–924, [doi:10.26421/qic8.10-2](https://doi.org/10.26421/qic8.10-2) (Theorem 5 for the square-lattice QMA-completeness, Theorem 4 for the planar case, Theorem 6 and Section 5 for universal adiabatic computation; numbering of the arXiv version [quant-ph/0504050](https://arxiv.org/abs/quant-ph/0504050)).
- D. Aharonov, W. van Dam, J. Kempe, Z. Landau, S. Lloyd and O. Regev, “Adiabatic Quantum Computation is Equivalent to Standard Quantum Computation”, *SIAM Journal on Computing* 37(1) (2007), 166–194, [doi:10.1137/S0097539705447323](https://doi.org/10.1137/S0097539705447323) (the two-dimensional six-state-particle adiabatic construction with an inverse-polynomial gap, used for part (b)).
