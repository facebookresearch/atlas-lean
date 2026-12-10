# Negative worldline weight on an antiferromagnetic triangle

On a triangle of antiferromagnetically coupled spins, a closed worldline sequence $|i_1\rangle \to |i_2\rangle \to |i_3\rangle \to |i_1\rangle$ containing three antiferromagnetic exchange events carries negative weight because each exchange event contributes a minus sign and their count is odd.

Consider a frustrated antiferromagnetic quantum spin-$1/2$ Hamiltonian with positive off-diagonal exchange couplings in the computational $Z$-basis on a graph containing an odd cycle, canonically a $3$-spin triangle. In the worldline / stochastic series expansion of $e^{-\beta H}$, each off-diagonal antiferromagnetic exchange event contributes a negative matrix-element factor (minus sign) to the configuration weight. Consequently, a closed worldline sequence $|i_1\rangle \to |i_2\rangle \to |i_3\rangle \to |i_1\rangle$ traversing three antiferromagnetic exchange transitions on a triangle carries an odd number of negative factors and hence a strictly negative worldline weight, producing a QMC sign problem in the computational $Z$-basis (Henelius and Sandvik 2000, §I; Troyer and Wiese 2005, Fig. 2(b)).

## Depends on

- [Stoquastic and termwise stoquastic Hamiltonians](stoquastic-hamiltonian-definition.md)
- [QMC average sign and bosonic free-energy difference](qmc-average-sign-and-free-energy-difference.md)
- [Pauli group modulo phase](../../../../QuantumInformation/quantum-foundations/pauli-groups-and-clifford-observables/pauli-group-modulo-i.md)

## Proof depends on

- [Stoquastic and termwise stoquastic Hamiltonians](stoquastic-hamiltonian-definition.md)
- [QMC average sign and bosonic free-energy difference](qmc-average-sign-and-free-energy-difference.md)
- [Pauli group modulo phase](../../../../QuantumInformation/quantum-foundations/pauli-groups-and-clifford-observables/pauli-group-modulo-i.md)

## Sources

- P. Henelius and A. W. Sandvik, *Sign problem in Monte Carlo simulations of frustrated quantum spin systems*, Physical Review B 62(2) (2000), 1102–1113, §I, [DOI:10.1103/PhysRevB.62.1102](https://doi.org/10.1103/PhysRevB.62.1102), [arXiv:cond-mat/0001351](https://arxiv.org/abs/cond-mat/0001351).
- M. Troyer and U.-J. Wiese, *Computational complexity and fundamental limitations to fermionic quantum Monte Carlo simulations*, Physical Review Letters 94(17) (2005), 170201, Fig. 2(b), [DOI:10.1103/PhysRevLett.94.170201](https://doi.org/10.1103/PhysRevLett.94.170201), [arXiv:cond-mat/0408370](https://arxiv.org/abs/cond-mat/0408370).
