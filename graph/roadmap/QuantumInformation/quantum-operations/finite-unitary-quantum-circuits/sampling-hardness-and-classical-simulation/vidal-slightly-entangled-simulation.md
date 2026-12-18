# Vidal: efficient classical simulation of slightly entangled quantum computations

Vidal showed that a pure-state computation on a line of qubits whose Schmidt rank across every cut stays at most χ can be simulated step by step with a matrix-product description, using O(χ³) basic operations per two-qubit gate in an idealized arithmetic model that counts small diagonalizations as basic steps.

**Theorem (Vidal, 2003).** Consider $n$ qubits in a fixed linear order, an initial product state given by $n$ single-qubit vectors, and a sequence of $T$ gates, each a $2 \times 2$ unitary on one qubit or a $4 \times 4$ unitary on two adjacent qubits, given by its complex matrix entries. Suppose that after every gate, for every $k \in \{1, \dots, n-1\}$, the Schmidt rank of the current state across the cut $\{1, \dots, k\} : \{k+1, \dots, n\}$ is at most $\chi$.

Work in the *idealized arithmetic model*: arithmetic operations and square roots on complex numbers are exact unit-cost steps, and the eigendecomposition of a Hermitian matrix (equivalently the singular value decomposition of a matrix) of dimension at most $2\chi$ is a primitive charged $O(\chi^3)$ steps. In this model there is an algorithm that maintains an exact canonical matrix-product description $\{\Gamma^{[l]}, \lambda^{[l]}\}$ of the current state, with every bond dimension at most $\chi$, using $O(n)$ steps for initialization, $O(\chi^2)$ steps per one-qubit gate and $O(\chi^3)$ steps per two-qubit gate, so $O(n + T\chi^3)$ steps in total. From this description any amplitude $\langle z | \psi \rangle$, $z \in \{0,1\}^n$, and the expectation of any product of single-qubit operators are computed with $O(n\chi^2)$ further arithmetic operations.

This is an operation count, not a bit-complexity bound: on a classical Turing machine the same procedure run with finite-precision numbers is a numerical simulation whose error analysis is not part of this statement.

## Expansion

The state is stored in Vidal's canonical form, with a tensor $\Gamma^{[l]}_{\alpha\beta}{}^{i}$ for each qubit and the Schmidt coefficients $\lambda^{[l]}$ of each contiguous cut, so that the bond dimension at cut $l$ equals the Schmidt rank there. A product state has all bond dimensions $1$. A one-qubit gate on qubit $l$ updates $\Gamma^{[l]}$ alone. A two-qubit gate on qubits $l, l+1$ contracts $\lambda^{[l-1]} \Gamma^{[l]} \lambda^{[l]} \Gamma^{[l+1]} \lambda^{[l+1]}$ with the gate into a matrix of dimension at most $2\chi \times 2\chi$ and restores canonical form by diagonalizing the corresponding reduced density matrix (or by a singular value decomposition); by hypothesis at most $\chi$ new Schmidt coefficients are nonzero, so the new bond dimension is again at most $\chi$. Vidal states the result with $\chi$ the maximal Schmidt rank over all bipartitions and handles gates on non-adjacent qubits by $O(n)$ adjacent swaps; the nearest-neighbour version here needs only the contiguous cuts that the canonical form stores. Amplitudes are products of $n$ matrices of size at most $\chi$.

Key unstated prerequisites needed before this node is ready for formalization:

- The Schmidt decomposition and Schmidt rank across a bipartition.
- Matrix product states in Vidal's canonical form and the equality of bond dimensions with contiguous-cut Schmidt ranks.
- The two-site update by eigendecomposition or singular value decomposition, and the idealized cost model charging it $O(\chi^3)$ steps.

## Depends on

- [Matrix product state (MPS) and bond dimension](../../../quantum-states-distances-and-entropy/matrix-product-states-and-parent-hamiltonians/matrix-product-state-and-bond-dimension.md)
- [Schmidt decomposition](../../../quantum-foundations/schmidt-decomposition.md)

## Proof depends on

- [Matrix product state (MPS) and bond dimension](../../../quantum-states-distances-and-entropy/matrix-product-states-and-parent-hamiltonians/matrix-product-state-and-bond-dimension.md)
- [Schmidt decomposition](../../../quantum-foundations/schmidt-decomposition.md)

## Sources

- G. Vidal, “Efficient Classical Simulation of Slightly Entangled Quantum Computations”, *Physical Review Letters* 91(14) (2003), 147902, [doi:10.1103/physrevlett.91.147902](https://doi.org/10.1103/physrevlett.91.147902) (Theorem 1, with the canonical decomposition (4), the one-qubit update costing $O(\chi^2)$ basic operations, the two-qubit update costing $O(\chi^3)$ basic operations, and the simulation protocol stated before Theorem 1).
