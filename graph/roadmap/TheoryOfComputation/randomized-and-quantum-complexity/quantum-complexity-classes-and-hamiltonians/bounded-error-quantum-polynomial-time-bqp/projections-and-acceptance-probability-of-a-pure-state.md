# Projective outcomes and the acceptance probability of a pure state

1. Let $(E_a)_{a\in A}$ be a projective [measurement](../../../../QuantumInformation/quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md) on $\mathbb C^\iota$ and $u\in\mathbb C^\iota$ a unit vector. The probability of the outcome $a$ in the pure state $uu^*$, which is $u^*E_au$ by the Born rule, equals $\lVert E_au\rVert^2$, the squared norm of the projection of $u$.
2. Let $\psi$ be a unit vector on $N$ qubits, in the basis of the [encoded 2-local gates](../../../complexity-classes/time-and-space-complexity-classes/qgate.md), and let $\Pi$ be the [accepting projector](accept-projector.md). The [acceptance probability](../../../complexity-classes/time-and-space-complexity-classes/accept-prob.md) of the state vector $\psi$ is the probability of the projector $\Pi$ in the pure state $\psi\psi^*$:

$$
\sum_{x\,:\ \text{qubit }0\text{ of }x\text{ is }1}|\psi_x|^2=\operatorname{Tr}(\Pi\,\psi\psi^*)=\lVert\Pi\psi\rVert^2 .
$$

So the acceptance probability of a circuit can be computed from its state vector or from its density matrix.

## Depends on

- [Positive-operator-valued measurements and the Born rule](../../../../QuantumInformation/quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)
- [Density matrices, pure states and reduced states](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Encoded 2-local quantum gate](../../../complexity-classes/time-and-space-complexity-classes/qgate.md)
- [Acceptance probability of a quantum state](../../../complexity-classes/time-and-space-complexity-classes/accept-prob.md)
- [Accepting projector](accept-projector.md)

## Proof depends on

- [Born rule as a quadratic form](accept-prob-eq-re-star-dot-product-accep.md)

## Expansion

A good expansion first checks the statement against the cited section, and then derives item 1 from $E_a=E_a^*E_a$ and item 2 from item 1 and the quadratic form of the acceptance probability.

## Related topics

- [Born rule for the output qubit](../../../../QuantumInformation/quantum-operations/quantum-circuits-as-unitary-channels/output-povm-measure-vec-state.md): the same probability as the measurement of qubit $0$.

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, Section 2.3 (measurements),
  <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf> (not read; unverified). The proofs are derived here.
