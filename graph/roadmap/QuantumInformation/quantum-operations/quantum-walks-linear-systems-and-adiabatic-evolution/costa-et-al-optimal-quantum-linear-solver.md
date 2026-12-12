# Costa–An–Sanders–Su–Babbush–Berry: optimal-scaling quantum linear systems solver

Using a discrete adiabatic theorem followed by eigenstate filtering, Costa et al. solve the quantum linear systems problem with O(κ log(1/ε)) expected queries to a unit-normalized block encoding of the matrix and to a state-preparation unitary, which is strictly linear in the condition number κ.

**Theorem (Costa–An–Sanders–Su–Babbush–Berry, 2022).** Let $\kappa \ge 1$ and let $A$ be an invertible $N \times N$ complex matrix with $\|A\| = 1$ and $\|A^{-1}\| = \kappa$ (spectral norm). Assume access to a unitary $U_A$ that is an exact block encoding of $A$ with normalization $1$, that is $(\langle 0^a | \otimes I) U_A (|0^a\rangle \otimes I) = A$ for an $a$-qubit ancilla register, and to a unitary $U_b$ with $U_b |0\rangle = |b\rangle$ for a unit vector $|b\rangle \in \mathbb{C}^N$; each oracle may be applied forwards, backwards and with control. For every $\varepsilon \in (0, 1/2]$ there is a quantum algorithm that outputs a flag together with a state, such that the flag reports success with probability at least $1/2$ and, on success, the state is within Euclidean distance $\varepsilon$ of $|x\rangle = A^{-1}|b\rangle / \|A^{-1}|b\rangle\|$; each attempt uses $O(\kappa \log(1/\varepsilon))$ applications of $U_A$, $U_A^{\dagger}$, $U_b$, $U_b^{\dagger}$ and their controlled versions, so repeating until success uses $O(\kappa \log(1/\varepsilon))$ oracle calls in expectation (equivalently $O(\kappa(1 + \log(1/\varepsilon)))$ for all $\varepsilon \in (0, 1)$). The implied constant is absolute, independent of $N$, $\kappa$ and $\varepsilon$.

A block encoding with normalization $\alpha > 1$ gives access only to $A/\alpha$, whose norm is $1/\alpha < 1$; the statement is made only for unit normalization $\|A\| = 1$ and is not claimed uniformly in $\alpha$. In the sparse-access query model, no relativizing algorithm improves the dependence to $\kappa^{1-\delta}$ (the existing linked lower bound); transferring that bound to the block-encoding oracle model needs a reduction not stated here, and the joint lower bound $\Omega(\kappa \log(1/\varepsilon))$ that the paper cites is attributed there to a work in preparation and is not claimed.

## Expansion

The algorithm walks adiabatically, in the discrete-time sense, along a path of block-encoded Hamiltonians $H(s)$ built from $A$ and the projector $Q_b = I - |b\rangle\langle b|$, whose null space contains the solution at $s = 1$; the walk operator is obtained by qubitization of a symmetric block encoding of $H(s)$. A discrete adiabatic theorem with error bounds integrated over the spectral gap of $H(s)$, which is bounded below in terms of $1 - f(s)$ and $f(s)/\kappa$ for the schedule $f$, shows that $O(\kappa)$ walk steps reach a state whose overlap with the solution is at least a constant. Eigenstate filtering by a minimax polynomial, implemented by quantum singular value transformation with $O(\kappa \log(1/\varepsilon))$ further queries, then projects onto the solution up to error $\varepsilon$ and flags failure; at most two attempts are needed on average.

Key unstated prerequisites needed before this node is ready for formalization:

- Block encodings, qubitization of symmetric block encodings, and quantum singular value transformation.
- A discrete-time adiabatic theorem with explicit gap-dependent error bounds for products of walk operators.
- The spectral gap of the linear-systems Hamiltonian path and the adapted schedule.
- Eigenstate filtering by minimax polynomials with a success flag.

## Depends on

- [Harrow–Hassidim–Lloyd (HHL) quantum linear systems algorithm](hhl-quantum-linear-systems-algorithm.md)
- [Block encoding](../../../ComputerScience/quantum-algorithms/shor-s-order-finding-algorithm/fourier-transforms-block-encodings-and-error-budgets/block-encodings-and-their-products/is-block-encoding.md)
- [No relativizing quantum linear systems algorithm beats linear condition-number scaling](condition-number-lower-bound-for-quantum-linear-systems.md)

## Proof depends on

- [Block encoding](../../../ComputerScience/quantum-algorithms/shor-s-order-finding-algorithm/fourier-transforms-block-encodings-and-error-budgets/block-encodings-and-their-products/is-block-encoding.md)
- [Rigorous quantum adiabatic theorem and inverse-gap-squared scaling](rigorous-quantum-adiabatic-theorem-and-gap-scaling.md)
- [Quantum singular value transformation (QSVT) theorem](../lcu-qsp-and-qsvt/quantum-singular-value-transformation-theorem.md)

## Sources

- P. C. S. Costa, D. An, Y. R. Sanders, Y. Su, R. Babbush and D. W. Berry, “Optimal Scaling Quantum Linear-Systems Solver via Discrete Adiabatic Theorem”, *PRX Quantum* 3(4) (2022), 040303, [doi:10.1103/prxquantum.3.040303](https://doi.org/10.1103/prxquantum.3.040303) (Section V, Theorem 19, with its proof; Theorems 3 and 15 for the discrete adiabatic theorems; Theorem 17 for the linear-in-$\kappa$ adiabatic step; Appendix E for the block encoding of $H(s)$).
