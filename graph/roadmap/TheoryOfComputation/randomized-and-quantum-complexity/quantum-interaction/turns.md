# Turns in a quantum interaction

Fix an input string $x$ of length $n$ and a number $m=m(n)\geq 0$ of messages. An $m$-message interaction specifies a verifier $V$ and a compatible prover $P$. For each message they agree on its register, a specified finite collection of qubits. Each party has its own private memory. A turn is a quantum channel (a completely positive, trace-preserving linear map) acting on the party's current private memory and any incoming message. It produces the party's next memory and any outgoing message, leaving the other party's memory untouched. The first sender prepares its message locally; the parties have no initial shared quantum state.

Messages alternate. If $m>0$, the verifier receives the last message: the verifier sends first for even $m$, and the prover sends first for odd $m$. The verifier's final operation produces a decision by a binary measurement rather than sending another message; in the circuit model it produces a designated output qubit for this measurement. For $m=0$ only the verifier runs, with no message sent in either direction.

In a quantum interactive proof system the verifier's $\lfloor m(n)/2\rfloor+1$ circuits on inputs of length $n$ form part of a polynomial-time generated family, and the number of messages is polynomially bounded in $n$. The prover may use arbitrary compatible channels and arbitrary finite private memory; no computational bound is imposed on it.

## Depends on

- [Quantum channel](../../../QuantumInformation/quantum-operations/quantum-channel.md)
- [Positive-operator-valued measurements and the Born rule](../../../QuantumInformation/quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Proof depends on

None.

## Sources

- J. Watrous, “Quantum computational complexity,” *Encyclopedia of Complexity and Systems Science*, Springer, 2009, [arXiv:0804.3401v1](https://arxiv.org/abs/0804.3401v1), §II.2 (channel model) and §VI.1, pp. 25–26 and Figure 11 (input, circuits, memory, message order, and final output); §VI.2 (zero messages).
- G. Gutoski and J. Watrous, “Toward a general theory of quantum games,” STOC 2007, [arXiv:quant-ph/0611234v2](https://arxiv.org/abs/quant-ph/0611234v2), §3, Definitions 3–4 and Figure 2 (local initialization, finite memory spaces, and channels with matching inputs and outputs).
