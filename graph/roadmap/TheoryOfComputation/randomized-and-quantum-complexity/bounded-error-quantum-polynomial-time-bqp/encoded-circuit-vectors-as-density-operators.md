# Encoded circuit vectors as density operators

Let $N$ be a number of qubits, and read a state vector $\psi$ on $N$ qubits, with amplitudes $\psi(s)$ at the basis indices $s \in \{0, \dots, 2^N - 1\}$ and qubit $k$ the bit $\lfloor s / 2^k \rfloor \bmod 2$ of $s$, as the vector $\sum_s \psi(s) e_s$ of $\mathbb{C}^{2^N}$ in its standard basis $(e_s)$. Let $\psi$ be a unit vector.

1. **Basis outcomes.** For every basis index $x$, $\lvert \psi(x) \rvert^2 = \langle e_x e_x^*, \psi \psi^* \rangle$, the probability of outcome $x$ when the computational-basis measurement is applied to the pure state $\psi \psi^*$.
2. **Acceptance.** The [acceptance probability](../../complexity-classes/time-and-space-complexity-classes/accept-prob.md) of $\psi$, the sum of $\lvert \psi(s) \rvert^2$ over the indices $s$ whose qubit $0$ is $1$, equals $\langle \Pi, \psi \psi^* \rangle$. Here $\Pi$ is the diagonal projector onto the basis vectors $e_s$ whose qubit $0$ is $1$, so this is the probability that measuring qubit $0$ of $\psi \psi^*$ gives $1$.
3. **Circuits.** For a list of 2-local gates that are all [well formed](../../complexity-classes/time-and-space-complexity-classes/qgate-well-formed.md) on $N$ qubits, with [circuit matrix](../../complexity-classes/circuit-matrices-and-register-pair-layouts/circuit-matrix.md) $C$, the unitary channel $X \mapsto C X C^*$ sends $\psi \psi^*$ to $\varphi \varphi^*$, where $\varphi = C\psi$ is the result of [applying the circuit](../../complexity-classes/time-and-space-complexity-classes/apply-circuit.md) to $\psi$.

Both sides of each identity use the same coefficient vector $\psi$.

## Depends on

- [Matrix of a gate list](../../complexity-classes/circuit-matrices-and-register-pair-layouts/circuit-matrix.md)
- [Acceptance probability of a quantum state](../../complexity-classes/time-and-space-complexity-classes/accept-prob.md)
- [Applying a quantum circuit to a state](../../complexity-classes/time-and-space-complexity-classes/apply-circuit.md)
- [Well-formed quantum gate](../../complexity-classes/time-and-space-complexity-classes/qgate-well-formed.md)
- [Encoded 2-local quantum gate](../../complexity-classes/time-and-space-complexity-classes/qgate.md)
- [Density matrices, pure states and reduced states](../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Proof depends on

- [Born rule and unitary evolution for pure states](born-rule-and-unitary-evolution-of-pure-states.md)
- [A gate-list channel acts as the circuit](../../../QuantumInformation/quantum-operations/quantum-circuits-as-unitary-channels/circuit-channel-vec-state.md): the circuit clause, for the unitary channel of a well-formed gate list on a unit vector
- [Born rule for the output qubit](../../../QuantumInformation/quantum-operations/quantum-circuits-as-unitary-channels/output-povm-measure-vec-state.md): the acceptance clause

## Proof sketch

The basis-outcome clause is the measurement clause of the [Born rule and unitary evolution for pure states](born-rule-and-unitary-evolution-of-pure-states.md) for the projection $e_x e_x^*$, since $e_x^* \psi = \psi(x)$. The acceptance clause applies the same clause to $\Pi$, with $\lVert \Pi \psi \rVert^2$ the sum of $\lvert \psi(s) \rvert^2$ over the accepted indices. The checked [Born rule for the output qubit](../../../QuantumInformation/quantum-operations/quantum-circuits-as-unitary-channels/output-povm-measure-vec-state.md) states it for the measurement of global qubit $0$. The circuit clause is the unitary-evolution clause for $U = C$. The checked statement that [a gate-list channel acts as the circuit](../../../QuantumInformation/quantum-operations/quantum-circuits-as-unitary-channels/circuit-channel-vec-state.md) gives it for the channel of a well-formed gate list, and there $C$ maps $\psi$ to the result of applying the circuit. Both statements read the $N = v + m$ qubits on a pair of registers through a fixed [relabeling](../../complexity-classes/circuit-matrices-and-register-pair-layouts/qubit-split.md) of the basis indices, which preserves each identity.

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>: Sections 2.1.2, 2.2 and 2.3.1, as on the page on the [Born rule and unitary evolution for pure states](born-rule-and-unitary-evolution-of-pure-states.md).
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge University Press, 2000, Chapter 2 (density operators of pure states, measurement) and Chapter 4 (quantum circuits), the source of the two checked statements above.
