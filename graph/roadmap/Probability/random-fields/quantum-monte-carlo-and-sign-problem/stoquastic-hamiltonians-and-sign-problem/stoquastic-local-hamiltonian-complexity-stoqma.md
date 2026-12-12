# Complexity of the stoquastic local Hamiltonian problem

Approximating the ground-state energy of a termwise stoquastic $k$-local Hamiltonian to inverse-polynomial precision lies in $\mathrm{AM} \cap \mathrm{QMA}$ and is $\mathrm{MA}$-hard, while the frustration-free $k \ge 6$ projector case is $\mathrm{MA}$-complete.

Consider the promise problem **Stoquastic $k$-Local Hamiltonian** ($k \ge 2$): given a termwise stoquastic $k$-local Hamiltonian $H = \sum_{a=1}^m H_a$ on $n$ qubits with $\|H_a\| \le \operatorname{poly}(n)$ and thresholds $a < b$ with $b - a \ge 1/\operatorname{poly}(n)$, decide whether the ground-state energy satisfies $E_0(H) \le a$ (YES) or $E_0(H) \ge b$ (NO).

1. (Containment in $\mathrm{AM} \cap \mathrm{QMA}$) For every constant $k$, Stoquastic $k$-Local Hamiltonian lies in $\mathrm{AM} \cap \mathrm{QMA}$ (Bravyi, DiVincenzo, Oliveira, and Terhal 2008, Theorem 6; in contrast to general $2$-local Hamiltonians, which are $\mathrm{QMA}$-complete).
2. ($\mathrm{MA}$-hardness) Stoquastic $6$-Local Hamiltonian is $\mathrm{MA}$-hard, and for every constant $k$ Stoquastic $k$-Local Hamiltonian reduces in polynomial time to Stoquastic $2$-Local Hamiltonian by stoquastic perturbation gadgets, so Stoquastic $2$-Local Hamiltonian is $\mathrm{MA}$-hard (Bravyi, DiVincenzo, Oliveira, and Terhal 2008, §2).
3. (Frustration-free subclass in $\mathrm{MA}$) If every YES instance is frustration-free ($E_0(H) = 0$ with $H_a \succeq 0$), the problem lies in $\mathrm{MA}$ for every constant $k$, and for $k \ge 6$ with projector terms $H_a$ it is $\mathrm{MA}$-complete (Bravyi and Terhal 2009, Theorems 1.4 and 1.9).

## Depends on

- [Perron–Frobenius nonnegativity of stoquastic ground states](stoquastic-perron-frobenius-ground-state.md)
- [Local Hamiltonian operator](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/hamiltonian.md)
- [Ground state energy of a local Hamiltonian](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/ground-energy.md)
- [QMA complexity class for promise problems](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/qmapromise.md)

## Proof depends on

- [Perron–Frobenius nonnegativity of stoquastic ground states](stoquastic-perron-frobenius-ground-state.md)
- [Local Hamiltonian operator](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/hamiltonian.md)
- [QMA complexity class for promise problems](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/qmapromise.md)

## Expansion

Decompose into: (a) $\mathrm{AM}$ upper bound via random-walk estimation of $\langle \psi | (I - \beta H)^t | \psi \rangle$ for nonnegative states (Bravyi–DiVincenzo–Oliveira–Terhal, Theorem 6); (b) stoquastic Feynman–Kitaev clock-Hamiltonian construction proving $\mathrm{MA}$-hardness for $6$-local and $2$-local stoquastic Hamiltonians via perturbation gadgets; and (c) the Bravyi–Terhal random-walk $\mathrm{MA}$ protocol and hardness reduction for $k \ge 6$ frustration-free stoquastic projector Hamiltonians (Theorems 1.4 and 1.9).

## Sources

- S. Bravyi, D. P. DiVincenzo, R. I. Oliveira, and B. M. Terhal, *The complexity of stoquastic local Hamiltonian problems*, Quantum Information & Computation 8(5) (2008), 361–385, §2 and Theorem 6, [QIC](https://dl.acm.org/doi/10.5555/2011772.2011773), [arXiv:quant-ph/0606140](https://arxiv.org/abs/quant-ph/0606140).
- S. Bravyi and B. Terhal, *Complexity of stoquastic frustration-free Hamiltonians*, SIAM Journal on Computing 39(4) (2009), 1462–1485, Theorems 1.4 and 1.9, [DOI:10.1137/08072689X](https://doi.org/10.1137/08072689X), [arXiv:0806.1746](https://arxiv.org/abs/0806.1746).
