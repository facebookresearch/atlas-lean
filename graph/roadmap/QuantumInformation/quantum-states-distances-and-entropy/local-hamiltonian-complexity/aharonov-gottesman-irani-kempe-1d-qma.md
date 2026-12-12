# Aharonov–Gottesman–Irani–Kempe: the local Hamiltonian problem on a line is QMA-complete

Aharonov, Gottesman, Irani and Kempe proved that the local Hamiltonian problem remains QMA-complete for nearest-neighbour interactions on a one-dimensional chain of 12-state particles, and that one-dimensional adiabatic quantum computation is universal.

**Theorem (Aharonov–Gottesman–Irani–Kempe, 2009).** Let $H = \sum_{i=1}^{n-1} H_{i,i+1}$ act on $(\mathbb{C}^{12})^{\otimes n}$, where each $H_{i,i+1}$ is a Hermitian operator acting on particles $i$ and $i+1$ with $\|H_{i,i+1}\| \le \mathrm{poly}(n)$ and entries specified with $\mathrm{poly}(n)$ bits. Given $a < b$ with $b - a \ge 1/\mathrm{poly}(n)$, deciding whether the ground energy of $H$ is at most $a$ or at least $b$ (promised one holds) is $\mathrm{QMA}$-complete. Moreover, adiabatic quantum computation with one-dimensional nearest-neighbour Hamiltonians on particles of bounded dimension is polynomially equivalent to the circuit model.

## Expansion

Membership in $\mathrm{QMA}$ follows as for the general local Hamiltonian problem. Hardness uses a history-state construction in which the clock is not a separate register: the 12 particle states encode qubit data, gate-in-progress markers and turn markers, and a set of nearest-neighbour transition rules moves a "gate particle" back and forth along the chain, applying one layer of the circuit per sweep. A clairvoyance lemma guarantees that, apart from legal configurations, every configuration is detected locally or evolves into an illegal one within polynomially many steps, giving an inverse-polynomial spectral gap via projection lemmas.

Key unstated prerequisites needed before this node is ready for formalization:

- $\mathrm{QMA}$, the local Hamiltonian problem and Kitaev's history-state completeness and soundness bounds.
- Tiling-style local transition rules on a line and the clairvoyance lemma.
- Projection lemmas and spectral-gap bounds for propagation Hamiltonians.

## Depends on

- [The 2-local Hamiltonian problem is QMA-complete](../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/local-hamiltonian-qma-complete.md)
- [History-state completeness bound](../../../TheoryOfComputation/randomized-and-quantum-complexity/history-state-completeness-bound.md)

## Proof depends on

- [The 2-local Hamiltonian problem is QMA-complete](../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/local-hamiltonian-qma-complete.md)
- [History-state completeness bound](../../../TheoryOfComputation/randomized-and-quantum-complexity/history-state-completeness-bound.md)

## Sources

- D. Aharonov, D. Gottesman, S. Irani and J. Kempe, “The Power of Quantum Systems on a Line”, *Communications in Mathematical Physics* 287(1) (2009), 41–65, [doi:10.1007/s00220-008-0710-3](https://doi.org/10.1007/s00220-008-0710-3) (main theorems, stated in Section 1).
