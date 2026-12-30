# Every rank-one density matrix is a pure state, unique up to a phase

Let $\iota$ be a finite index set and $\rho$ a [density matrix](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md) on $\mathbb C^\iota$ of rank one. Then there is a unit vector $u\in\mathbb C^\iota$ with $\rho=uu^*$, and the unit vectors $v$ with $\rho=vv^*$ are exactly the vectors $v=cu$ with $c\in\mathbb C$, $|c|=1$.

That the matrix $uu^*$ of a unit vector is a density matrix, and that it does not change when $u$ is multiplied by such a scalar, is part of the [definition of pure states](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md).

## Depends on

- [Density matrices, pure states and reduced states](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Proof depends on

- [Spectral theorem for Hermitian matrices](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md)

## Expansion

A good expansion first checks the statement against the cited section, and then uses a spectral decomposition of $\rho$, in which exactly one eigenvalue is nonzero.

## Related topics

- [Unitary evolution and elementary gates](../../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md): the evolution of state vectors and of density operators.
- [A gate-list channel acts as the circuit](../../../../QuantumInformation/quantum-operations/quantum-circuits-as-unitary-channels/circuit-channel-vec-state.md): the same for a circuit applied to a pure state.

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, Section 2.1
  (pure states, equation (2.12), and the remark that a pure state determines its unit vector only up
  to a scalar of modulus one), <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf> (not read; unverified). The proof is derived here.
