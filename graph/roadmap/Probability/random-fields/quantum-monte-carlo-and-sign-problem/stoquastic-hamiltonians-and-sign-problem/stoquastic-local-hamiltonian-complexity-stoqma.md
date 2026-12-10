# Complexity of the stoquastic local Hamiltonian problem (StoqMA)

Approximating the ground-state energy of a termwise stoquastic $k$-local Hamiltonian to inverse-polynomial precision is complete for the class $\mathrm{StoqMA}$, which sits between $\mathrm{MA}$ and $\mathrm{AM} \cap \mathrm{QMA}$.

Consider the promise problem **Stoquastic $k$-Local Hamiltonian** ($k \ge 2$): given a termwise stoquastic $k$-local Hamiltonian $H = \sum_{a=1}^m H_a$ on $n$ qubits with $\|H_a\| \le \operatorname{poly}(n)$ and thresholds $a < b$ with $b - a \ge 1/\operatorname{poly}(n)$, decide whether the ground-state energy satisfies $E_0(H) \le a$ (YES) or $E_0(H) \ge b$ (NO).

1. (Containment in $\mathrm{AM} \cap \mathrm{QMA}$) For every constant $k$, Stoquastic $k$-Local Hamiltonian lies in $\mathrm{AM} \cap \mathrm{QMA}$ (in contrast to general $2$-local Hamiltonians, which are $\mathrm{QMA}$-complete).
2. ($\mathrm{StoqMA}$-completeness) For $k \ge 6$ (and for $2$-local stoquastic Hamiltonians via perturbation gadgets), Stoquastic $k$-Local Hamiltonian is complete for $\mathrm{StoqMA}$ (the class of promise problems verifiable by a classical reversible quantum circuit built from $\{X, \mathrm{CNOT}, \mathrm{Toffoli}\}$ gates with $|0\rangle$ and $|+\rangle$ ancillas and a single final $X$-basis measurement).
3. (Frustration-free subclass in $\mathrm{MA}$) If every YES instance is frustration-free ($E_0(H) = 0$ with $H_a \succeq 0$), the problem lies in $\mathrm{MA}$ for every constant $k$, and for $k \ge 6$ with projector terms $H_a$ it is $\mathrm{MA}$-complete (whereas the $2$-local frustration-free case reduces to quantum 2-SAT and lies in $\mathrm{P}$).

## Depends on

- [Perron–Frobenius nonnegativity of stoquastic ground states](stoquastic-perron-frobenius-ground-state.md)
- [Hamiltonian of a list of 2-local terms](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/hamiltonian.md)
- [Ground energy of a Hermitian matrix](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/ground-energy.md)
- [QMA for promise problems](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/qmapromise.md)

## Proof depends on

- [Perron–Frobenius nonnegativity of stoquastic ground states](stoquastic-perron-frobenius-ground-state.md)
- [Hamiltonian of a list of 2-local terms](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/hamiltonian.md)
- [QMA for promise problems](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/qmapromise.md)

## Expansion

Decompose into: (a) formal definition of $\mathrm{StoqMA}$ via $\{X, \mathrm{CNOT}, \mathrm{Toffoli}\}$ verifiers with $|0\rangle$ and $|+\rangle$ ancillas; (b) $\mathrm{AM}$ upper bound via random-walk estimation of $\langle \psi | (I - \beta H)^t | \psi \rangle$ for nonnegative states; (c) stoquastic Feynman–Kitaev clock-Hamiltonian construction proving $\mathrm{StoqMA}$-hardness; and (d) the Bravyi–Terhal random-walk $\mathrm{MA}$ protocol for frustration-free stoquastic Hamiltonians.

## Sources

- S. Bravyi, D. P. DiVincenzo, R. I. Oliveira, and B. M. Terhal, *The complexity of stoquastic local Hamiltonian problems*, Quantum Information & Computation 8(5) (2008), 361–385, Theorems 1–2, [QIC](https://dl.acm.org/doi/10.5555/2011772.2011773).
- S. Bravyi and B. Terhal, *Complexity of stoquastic frustration-free Hamiltonians*, SIAM Journal on Computing 39(4) (2009), 1462–1485, Theorems 1.1–1.2, [DOI:10.1137/08072689X](https://doi.org/10.1137/08072689X).
