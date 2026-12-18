# Gosset–Nagaj: quantum 3-SAT is $\mathrm{QMA}_1$-complete

Gosset and Nagaj proved that quantum 3-SAT, deciding whether three-qubit projectors from a fixed exactly implementable class have a common null vector or have ground energy at least one, is complete for QMA with perfect completeness; with Bravyi's 2-SAT algorithm this settles quantum k-SAT on qubits for every k.

**Theorem (Gosset–Nagaj, 2016).** Let $\mathcal{G} = \{\hat H, T, \mathrm{CNOT}\}$ with $\hat H$ the Hadamard gate and $T = \mathrm{diag}(1, e^{i\pi/4})$. $\mathrm{QMA}_1$ is the class of promise problems with a uniform polynomial-size family of verifier circuits over $\mathcal{G}$ that accept some witness with probability exactly $1$ on yes-instances and accept every witness with probability at most $1/3$ on no-instances. Let $\mathcal{P}$ be the set of three-qubit projectors $\Pi$ (on three of the $n$ qubits, tensored with the identity) such that either every matrix entry of $\Pi$ in the computational basis has the form $\frac14(a + ib + \sqrt2 c + i\sqrt2 d)$ with $a, b, c, d \in \mathbb{Z}$, or $U \Pi U^\dagger = |\chi\rangle\langle\chi|$ with $|\chi\rangle = \sqrt{1/3}\,|000\rangle - \sqrt{2/3}\,|001\rangle$ for a three-qubit unitary $U$ whose entries have that form. Quantum $3$-SAT is the promise problem: given projectors $\Pi_1, \dots, \Pi_r \in \mathcal{P}$ on $n$ qubits (listed with repetitions allowed), decide whether some nonzero $|\psi\rangle$ satisfies $\Pi_i|\psi\rangle = 0$ for all $i$ (yes) or $\langle\psi|\sum_i \Pi_i|\psi\rangle \ge 1$ for every unit vector $|\psi\rangle$ (no). Then:

(a) Quantum $3$-SAT is in $\mathrm{QMA}_1$ and is $\mathrm{QMA}_1$-hard under polynomial-time many-one reductions, hence $\mathrm{QMA}_1$-complete.

(b) For every $k \ge 3$, quantum $k$-SAT with $k$-qubit projectors of the form $\Pi \otimes I$, $\Pi \in \mathcal{P}$, is $\mathrm{QMA}_1$-hard, since every instance of quantum $3$-SAT on $n \ge k$ qubits is such an instance; the same membership argument places it in $\mathrm{QMA}_1$. For $k \ge 4$ this recovers Bravyi's hardness theorem.

(c) Combined with Bravyi's algorithm for quantum $2$-SAT, quantum $k$-SAT on qubits is decidable with polynomially many exact arithmetic operations for $k \le 2$ and is $\mathrm{QMA}_1$-complete for every $k \ge 3$.

## Expansion

Hardness maps a $g$-gate verifier circuit $U_X$ over $\mathcal{G}$ on $n + n_a$ qubits to a sum $H_X$ of $\Theta(n_a + g)$ projectors from $\mathcal{P}$ on $\Theta(n + n_a + g)$ qubits, using a new clock construction with two clock registers. Completeness (Theorem 1): $H_X$ has ground energy $0$ if and only if some witness is accepted with probability exactly $1$, proved by characterizing the zero-energy subspace as spanned by history states of accepting computations. Soundness (Theorem 2): if every witness is accepted with probability at most $1/3$, the ground energy of $H_X$ is $\Omega(g^{-6})$, proved with Kitaev's geometric lemma applied to the clock, propagation and output terms. Repeating each projector $\Theta(g^6)$ times scales the no-case energy to at least $1$, so the promise of the problem is met with a fixed constant threshold rather than an input-supplied polynomial. Membership in $\mathrm{QMA}_1$ (Appendix A, following Bravyi) uses that the eigenvalue of each $\Pi \in \mathcal{P}$ can be measured exactly with circuits over $\mathcal{G}$; this exactness is what the class $\mathcal{P}$ guarantees and why arbitrary-precision projector entries are excluded.

Key unstated prerequisites needed before this node is ready for formalization:

- $\mathrm{QMA}_1$ over the gate set $\{\hat H, T, \mathrm{CNOT}\}$ and exact measurement of projectors in $\mathcal{P}$ over that gate set.
- The two-register clock construction with three-qubit projectors and the characterization of its zero-energy states.
- Spectral gap lower bounds for propagation Hamiltonians restricted to legal clock subspaces.

## Depends on

- [Qudit local Hamiltonians, frustration-freeness and spectral gap](../lieb-robinson-bounds-and-area-laws/qudit-frustration-free-hamiltonian-and-spectral-gap.md)
- [QMA for promise problems](../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/qmapromise.md)
- [Bravyi: quantum 2-SAT is in polynomial time](bravyi-quantum-2-sat.md)

## Proof depends on

- [Qudit local Hamiltonians, frustration-freeness and spectral gap](../lieb-robinson-bounds-and-area-laws/qudit-frustration-free-hamiltonian-and-spectral-gap.md)
- [QMA for promise problems](../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/qmapromise.md)
- [Bravyi: quantum 2-SAT is in polynomial time](bravyi-quantum-2-sat.md)
- [Kitaev's geometric lemma](../../../Analysis/hilbert-spaces/kitaev-s-geometric-lemma/kitaev-geometric-lemma.md)

## Sources

- D. Gosset and D. Nagaj, “Quantum 3-SAT is QMA1-complete”, *SIAM Journal on Computing* 45(3) (2016), 1080–1128, [doi:10.1137/140957056](https://doi.org/10.1137/140957056) (Section 2: Definition 2 of $\mathrm{QMA}_1$, Definition 3 of $\mathcal{P}$, Definition 4 of quantum 3-SAT; Theorems 1 and 2; membership in Appendix A).
- S. Bravyi, “Efficient algorithm for a quantum analogue of 2-SAT”, *Contemporary Mathematics* 536 (2011), 33–48, [doi:10.1090/conm/536/10552](https://doi.org/10.1090/conm/536/10552) (Section III, $\mathrm{QMA}_1$-completeness of quantum $k$-SAT for $k \ge 4$).
