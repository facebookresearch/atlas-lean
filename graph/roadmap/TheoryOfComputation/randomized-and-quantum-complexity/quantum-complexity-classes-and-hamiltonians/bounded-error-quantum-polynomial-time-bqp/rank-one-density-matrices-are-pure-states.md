# Every rank-one density matrix is a pure state, unique up to a phase

Let $\iota$ be a finite index set and $\rho$ a [density matrix](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md) on $\mathbb C^\iota$ of rank one. Then there is a unit vector $u\in\mathbb C^\iota$ with $\rho=uu^*$, and the unit vectors $v$ with $\rho=vv^*$ are exactly the vectors $v=cu$ with $c\in\mathbb C$, $|c|=1$.

That the matrix $uu^*$ of a unit vector is a density matrix, and that it does not change when $u$ is multiplied by such a scalar, is part of the [definition of pure states](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md).

## Depends on

- [Density matrices, pure states and reduced states](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Proof depends on

- [Spectral theorem for Hermitian matrices](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md)

## Proof sketch

By the [spectral theorem](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md), a density matrix of rank one has the form $\rho=\lambda uu^*$ for a unit vector $u$ and its only nonzero eigenvalue $\lambda$, and $\lambda=\operatorname{Tr}(\lambda uu^*)=\operatorname{Tr}\rho=1$. If $v=cu$ with $|c|=1$, then $vv^*=|c|^2uu^*=\rho$. Conversely, if $v$ is a unit vector with $vv^*=\rho=uu^*$, applying both sides to $u$ gives $u=(v^*u)\,v$. So $|v^*u|=1$, and $v=cu$ with $c=(v^*u)^{-1}$.

## Related topics

- [Unitary evolution and elementary gates](../../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md): the evolution of state vectors and of density operators.
- [Unitary channels act on pure states as the unitary on vectors](../../../../QuantumInformation/quantum-foundations/unitary-channels-act-on-pure-states-as-the-unitary-on-vectors.md): the two evolutions agree on a pure state.
- [A gate-list channel acts as the circuit](../../../../QuantumInformation/quantum-operations/quantum-circuits-as-unitary-channels/circuit-channel-vec-state.md): the same for a circuit applied to a pure state.

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, Section 2.1.2, p. 64
  (pure states, equations (2.12) and (2.13), and the remark that a pure state determines its unit vector only up
  to a scalar of modulus one), <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>. The proof is derived here.
