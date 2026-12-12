# Liu–Christandl–Verstraete: $N$-representability is QMA-complete

Liu, Christandl and Verstraete proved that deciding whether a given two-fermion reduced density matrix is consistent with some $N$-fermion state, or is at trace distance at least an inverse polynomial from every such reduction, is QMA-complete.

**Theorem (Liu–Christandl–Verstraete, 2007).** Fix a polynomial $P$ with $P(N) \ge 2N$ bounding the number of modes (so the admissible regime includes $d = 2N$). In the $N$-representability problem the size parameter is the particle number $N \ge 2$; the input is an integer number of fermionic modes $d$ satisfying $N \le d \le P(N)$, a two-fermion density matrix $\rho$ (a positive semidefinite operator of trace $1$ on the $\binom{d}{2}$-dimensional antisymmetric two-particle subspace $\Lambda^2 \mathbb{C}^d \subset \mathbb{C}^d \otimes \mathbb{C}^d$, each entry specified with $\mathrm{poly}(N)$ bits) and a real $\beta \ge 1/\mathrm{poly}(N)$ specified with $\mathrm{poly}(N)$ bits. With the unit-trace two-fermion reduction expressed in the ordered product basis $\{|i, j\rangle : 1 \le i, j \le d\}$ of $\mathbb{C}^d \otimes \mathbb{C}^d$ as $\rho^{(2)}_{ij,kl} = \frac{1}{N(N-1)} \langle a_k^\dagger a_l^\dagger a_j a_i \rangle$ (equivalently, in an orthonormal wedge basis $\{|i \wedge j\rangle : 1 \le i < j \le d\}$ of $\Lambda^2 \mathbb{C}^d$, the matrix elements carry the factor $\frac{2}{N(N-1)}$ so that $\operatorname{tr}(\rho^{(2)}) = 1$), the task is to decide whether $\rho = \mathrm{tr}_{3,\dots,N}(\sigma)$ for some $N$-fermion density matrix $\sigma$ (yes), or $\|\mathrm{tr}_{3,\dots,N}(\sigma) - \rho\|_1 \ge \beta$ for every $N$-fermion $\sigma$ (no), promised one holds. This problem is in $\mathrm{QMA}$, and it is $\mathrm{QMA}$-hard under polynomial-time Turing reductions; hence it is $\mathrm{QMA}$-complete in this sense.

## Expansion

Membership: the witness consists of polynomially many blocks, each supposedly a copy of an $N$-fermion state written on $d$ qubits by the Jordan–Wigner encoding. The verifier projects each block onto particle number $N$, estimates a complete set of two-particle observables, and compares with the expectation values of $\rho$; a Markov argument handles witnesses entangled across blocks. Hardness: a 2-local qubit Hamiltonian on $N$ qubits maps to a two-body fermionic Hamiltonian on $d = 2N$ modes, one fermion in two modes per qubit, with penalty terms enforcing single occupancy. Its ground energy is the minimum of a linear function of the two-body reduced state over the convex set of $N$-representable reductions, and a shallow-cut ellipsoid method with the representability oracle as approximate membership oracle locates that minimum to inverse-polynomial accuracy in polynomially many oracle calls. The trace-distance promise is part of the problem; switching to the Hilbert–Schmidt norm changes the admissible gap by a dimension-dependent factor and is not the same problem at the same $\beta$.

Key unstated prerequisites needed before this node is ready for formalization:

- Second quantization, the Jordan–Wigner encoding and two-fermion reduced density matrices with unit-trace normalization.
- QMA-completeness of the 2-local qubit Hamiltonian problem and its encoding into fermions with occupancy penalties.
- Convex optimization with an approximate membership oracle (shallow-cut ellipsoid method).

## Depends on

- [The 2-local Hamiltonian problem is QMA-complete](../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/local-hamiltonian-qma-complete.md)
- [Density matrices, pure states and reduced states](../density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Trace norm and trace distance](../density-matrices-and-fidelity/trace-norm-and-trace-distance.md)

## Proof depends on

- [The 2-local Hamiltonian problem is QMA-complete](../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/local-hamiltonian-qma-complete.md)
- [Density matrices, pure states and reduced states](../density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Sources

- Y.-K. Liu, M. Christandl and F. Verstraete, “Quantum computational complexity of the N-representability problem: QMA complete”, *Physical Review Letters* 98(11) (2007), 110503, [doi:10.1103/physrevlett.98.110503](https://doi.org/10.1103/physrevlett.98.110503) (main text of the letter: the problem statement with the trace-distance promise, the hardness proof via the fermionic encoding and the ellipsoid method, and the multi-copy QMA verifier; arXiv version [quant-ph/0609125](https://arxiv.org/abs/quant-ph/0609125)).
