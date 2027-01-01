# The accepting bit as a pure state trace

Let $N$ be a nonnegative integer. In the computational basis used for the encoded two-qubit gates, index the amplitudes of an $N$-qubit state $\psi$ by the integers $0\le x<2^N$. Assume $\sum_x |\psi_x|^2=1$ and write $\psi^*$ for the conjugate transpose.

For $N>0$, qubit $0$ is the least significant bit of $x$. The accepting outcome is $1$, so the accepting projector $\Pi$ is diagonal with entry $1$ at odd indices and $0$ at even indices. The acceptance probability of $\psi$ satisfies

$$
\sum_{\substack{0\le x<2^N\\ x\bmod 2=1}} |\psi_x|^2
=\operatorname{Tr}(\Pi\psi\psi^*)=\lVert\Pi\psi\rVert_2^2.
$$

Thus a circuit with final state $\psi$ has the same acceptance probability whether computed from its amplitudes or from its density matrix $\psi\psi^*$. For $N=0$ there is no output wire: by convention the sole index is $0$, the accepting projector is zero, and the empty sum gives acceptance probability zero.

## Depends on

- [Encoded 2-local quantum gate](../../../complexity-classes/time-and-space-complexity-classes/qgate.md)
- [Binary digit of a natural number](../../../complexity-classes/time-and-space-complexity-classes/q-bit.md)
- [Accepting projector](accept-projector.md)
- [Acceptance probability of a quantum state](../../../complexity-classes/time-and-space-complexity-classes/accept-prob.md)
- [Density matrices, pure states and reduced states](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Trace of a square matrix](../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md)

## Proof depends on

- [Pure states and squared norms of orthogonal projections](pure-states-and-squared-norms-of-orthogonal-projections.md)
- [Born rule as a quadratic form](accept-prob-eq-re-star-dot-product-accep.md)

## Related topics

- [Measurement of the output qubit](../../../../QuantumInformation/quantum-operations/quantum-circuits-as-unitary-channels/output-povm.md)
- [Born rule for the output qubit](../../../../QuantumInformation/quantum-operations/quantum-circuits-as-unitary-channels/output-povm-measure-vec-state.md)

## Sources

- The accepting-bit identity is derived here. For the measurement convention: J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, Section 2.3 (measurements), <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf> (not read; unverified).
