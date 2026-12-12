# Cubitt–Montanaro: complexity classification of 2-local Hamiltonian problems

Cubitt and Montanaro classified the local Hamiltonian problem for every fixed set of allowed interactions on at most two qubits, applied with arbitrary real weights of either sign: it is in P, NP-complete, StoqMA-complete or QMA-complete, according to explicit local-diagonalizability conditions.

**Theorem (Cubitt–Montanaro, 2016).** Let $\mathcal{S}$ be a fixed finite set of Hermitian matrices, each acting on one or two qubits. An instance of $\mathcal{S}$-Hamiltonian is an $n$-qubit Hamiltonian $H = \sum_{i=1}^{m} H^{(i)}$ with $m = \mathrm{poly}(n)$, where each $H^{(i)}$ is a real multiple $\alpha_i^{-1} M_i$ ($\alpha_i \in \mathbb{R} \setminus \{0\}$, either sign) of some $M_i \in \mathcal{S}$ placed on a chosen ordered set of distinct qubits and tensored with the identity elsewhere, with $\|H^{(i)}\| \le \mathrm{poly}(n)$ and entries specified by $\mathrm{poly}(n)$ bits, together with rationals $a < b$ of $\mathrm{poly}(n)$ digits and $b - a \ge 1/\mathrm{poly}(n)$; the promise is that the smallest eigenvalue of $H$ is at most $a$ or at least $b$, and the task is to decide which. Say $U \in SU(2)$ locally diagonalizes a $k$-qubit matrix $M$ if $U^{\otimes k} M (U^\dagger)^{\otimes k}$ is diagonal. Then:

1. If every matrix in $\mathcal{S}$ is $1$-local (a sum of single-qubit terms), $\mathcal{S}$-Hamiltonian is in $\mathrm{P}$.
2. Otherwise, if a single $U \in SU(2)$ locally diagonalizes every element of $\mathcal{S}$, including its $1$-local parts, $\mathcal{S}$-Hamiltonian is $\mathrm{NP}$-complete.
3. Otherwise, if there is $U \in SU(2)$ such that for every two-qubit $M_i \in \mathcal{S}$, $U^{\otimes 2} M_i (U^\dagger)^{\otimes 2} = \alpha_i Z \otimes Z + A_i \otimes I + I \otimes B_i$ with $\alpha_i \in \mathbb{R}$ and $A_i, B_i$ arbitrary single-qubit Hermitian matrices, $\mathcal{S}$-Hamiltonian is $\mathrm{StoqMA}$-complete.
4. In every remaining case, $\mathcal{S}$-Hamiltonian is $\mathrm{QMA}$-complete.

For example, $\mathcal{S} = \{Z \otimes Z, X \otimes I\}$ (the transverse-field Ising model) has diagonal two-qubit part, but no single $U$ diagonalizes both elements, so it falls in case 3, not case 2.

## Expansion

Membership in each class is direct: case 1 decouples into single qubits; in case 2, $U^{\otimes n}$ diagonalizes every term simultaneously, so a computational basis string is an NP witness; in case 3, conjugating by $U^{\otimes n}$ and by local diagonal unitaries gives a stoquastic Hamiltonian, so the problem lies in $\mathrm{StoqMA}$. Hardness combines a Lie-algebraic analysis of what the two-qubit parts can generate with perturbative-gadget reductions: if no $U$ makes all two-qubit parts of the form in case 3, the interactions can simulate, with inverse-polynomial error, a $\mathrm{QMA}$-complete family such as the Heisenberg or XY model; case 3 is interreducible with the transverse-field Ising model $\{ZZ, X\}$-Hamiltonian, which is $\mathrm{StoqMA}$-complete by Bravyi and Hastings; in case 2 the diagonal Ising-type interactions with weights of both signs encode $\mathrm{NP}$-hard spin-glass problems.

Key unstated prerequisites needed before this node is ready for formalization:

- $\mathrm{QMA}$, $\mathrm{StoqMA}$ and the local Hamiltonian problem with weights of both signs and polynomially bounded norms.
- Perturbative gadgets and simulation of one Hamiltonian family by another to inverse-polynomial precision.
- The $\mathrm{QMA}$-completeness of the Heisenberg and XY models, and $\mathrm{StoqMA}$-completeness of the transverse-field Ising model (Bravyi–Hastings).

## Depends on

- [The 2-local Hamiltonian problem is QMA-complete](../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/local-hamiltonian-qma-complete.md)

## Proof depends on

- [The 2-local Hamiltonian problem is QMA-complete](../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/local-hamiltonian-qma-complete.md)

## Sources

- T. Cubitt and A. Montanaro, “Complexity Classification of Local Hamiltonian Problems”, *SIAM Journal on Computing* 45(2) (2016), 268–316, [doi:10.1137/140998287](https://doi.org/10.1137/140998287) (Theorem 7 for the four-way classification; Definitions 1 and 2 for the problem and its promise; Theorem 6 recalls the $\mathrm{StoqMA}$-completeness of $\{ZZ, X\}$-Hamiltonian).
