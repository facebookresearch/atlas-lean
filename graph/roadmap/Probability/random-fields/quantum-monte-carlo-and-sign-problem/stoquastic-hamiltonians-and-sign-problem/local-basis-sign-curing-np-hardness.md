# NP-hardness of local-basis sign curing for two-local Hamiltonians

Deciding whether a local qubit Hamiltonian can be cured into a stoquastic Hamiltonian by single-qubit rotations is NP-hard with 1-local fields (NP-complete for Clifford rotations, and 3-local Clifford / 6-local orthogonal termwise), while pure 2-local unitary curing takes $O(n^3)$ real arithmetic operations.

Let $H = \sum_{e \in E} H_e + \sum_{v \in V} H_v$ be a local Hermitian Hamiltonian on $n$ qubits with rational Pauli coefficients, and let $\mathcal{U}_{\mathrm{loc}}$ be a group of single-qubit product transformations (such as single-qubit Cliffords $\mathrm{Cl}_1^{\otimes n}$, real orthogonal rotations $\mathrm{O}(2)^{\otimes n}$, or single-qubit unitaries $\mathrm{SU}(2)^{\otimes n}$). Two variants of the **local sign-curing problem** ask whether there exists $U = \bigotimes_{v=1}^n U_v \in \mathcal{U}_{\mathrm{loc}}$ such that $U H U^\dagger$ is globally stoquastic (a symmetric Z-matrix in the computational basis) or termwise stoquastic.

1. (Two-local global sign-curing dichotomy, Klassen et al.) For general $2$-local qubit Hamiltonians with $1$-local fields, deciding whether some $U \in \mathrm{SU}(2)^{\otimes n}$ makes $U H U^\dagger$ stoquastic is NP-hard, and NP-complete on the explicit family of Theorem 3.2 (membership in NP for general $H$ is open); single-qubit Clifford curing ($U \in \mathrm{Cl}_1^{\otimes n}$) is NP-complete. Conversely, for any strictly $2$-local (no $1$-local fields) qubit Hamiltonian, deciding whether some $U \in \mathrm{SU}(2)^{\otimes n}$ makes $U H U^\dagger$ stoquastic is decidable with $O(n^3)$ arithmetic operations over $\mathbb{R}$ (Klassen et al., Theorem 3.3).
2. (Termwise sign curing, Marvian–Lidar–Hen) For termwise stoquasticity, deciding curability under single-qubit Clifford transformations $\mathrm{Cl}_1^{\otimes n}$ is NP-complete for $3$-local Hamiltonians (Marvian–Lidar–Hen, Theorem 1), and deciding curability under single-qubit orthogonal rotations $\mathrm{O}(2)^{\otimes n}$ is NP-complete for $6$-local Hamiltonians (Marvian–Lidar–Hen, Theorem 2).

## Depends on

- [Stoquastic and termwise stoquastic Hamiltonians](stoquastic-hamiltonian-definition.md)
- [Bipartite local Z-sublattice rotation and odd-cycle obstruction to Z-sublattice sign curing](bipartite-sublattice-z-rotation-sign-curing.md)
- [Hamiltonian of a list of 2-local terms](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/hamiltonian.md)
- [Pauli strings and the Pauli group modulo $i$ as a Heisenberg group](../../../../QuantumInformation/quantum-foundations/pauli-groups-and-clifford-observables/pauli-group-modulo-i.md)

## Proof depends on

- [Stoquastic and termwise stoquastic Hamiltonians](stoquastic-hamiltonian-definition.md)
- [Bipartite local Z-sublattice rotation and odd-cycle obstruction to Z-sublattice sign curing](bipartite-sublattice-z-rotation-sign-curing.md)
- [MAXIMUM CUT is NP-complete](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/maximum-cut/max-cut-np-complete.md)

## Expansion

Decompose into: (a) algebraic characterization of single-qubit unitary orbits of two-qubit Pauli interaction matrices $M_{ab}$ under $\mathrm{SO}(3) \times \mathrm{SO}(3)$ that produce symmetric Z-matrices; (b) polynomial-time reduction proving NP-hardness (and NP-completeness on Theorem 3.2's explicit family and for single-qubit Cliffords) of 2-local global sign curing with 1-local fields (Klassen et al., Theorem 3.2) and 3-local Clifford / 6-local orthogonal termwise curing (Marvian–Lidar–Hen, Theorems 1–2); and (c) the $O(n^3)$ real-arithmetic algorithm for strictly 2-local Hamiltonians under $\mathrm{SU}(2)^{\otimes n}$ (Klassen et al., Theorem 3.3).

## Sources

- J. Klassen, M. Marvian, S. Piddock, M. Ioannou, I. Hen, and B. M. Terhal, *Hardness and ease of curing the sign problem for two-local qubit Hamiltonians*, SIAM Journal on Computing 49(6) (2020), 1332–1362, Theorems 3.2 and 3.3, [DOI:10.1137/19M1287511](https://doi.org/10.1137/19M1287511).
- M. Marvian, D. A. Lidar, and I. Hen, *On the computational complexity of curing non-stoquastic Hamiltonians*, Nature Communications 10 (2019), 1571, Theorems 1 and 2, [DOI:10.1038/s41467-019-09501-6](https://doi.org/10.1038/s41467-019-09501-6).
