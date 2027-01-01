# Executing input-dependent lists of verifier gates with a length-uniform circuit

Suppose a fixed deterministic polynomial-time multitape machine on a bit string $x$ outputs a list of gates on $w(n)$ qubits, where $n=|x|$ and $w$ is a fixed integer polynomial with $w(n)\ge\max(n,1)$. Each instruction specifies a Hadamard gate, a phase gate $S=\operatorname{diag}(1,i)$ or a Toffoli gate, with an ordered tuple of distinct wire indices of the required arity. The computation starts on the basis input $x$ followed by zeros, and measures wire zero in the computational basis at the end.

There is a polynomial-size family of circuits described in deterministic polynomial time from $1^n$ alone, using only the same three gates, zero preparations and discards, whose output on every basis input $x$ has exactly that measurement distribution. No coherent action on superpositions of different classical inputs is asserted.

## Depends on

- [Unitary evolution and elementary gates](../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md)
- [QIP for decision problems](qip-for-decision-problems.md): the verifier gate set and uniformity convention only.
- [Positive-operator-valued measurements and the Born rule](../../../QuantumInformation/quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Proof depends on

- [Logspace-uniform Boolean circuits characterize textbook polynomial time](../../complexity-classes/time-and-space-complexity-classes/logspace-uniform-circuit-characterization/logspace-uniform-circuits-characterize-p.md): decide whether a specified instruction occurs at a specified position.
- [Reversible simulation of classical circuits](bounded-error-quantum-polynomial-time-bqp/reversible-simulation-of-classical-circuits.md)
- Discarding one factor of a product state leaves the other factor unchanged.

## Expansion

Check the source for the verifier alphabet. Pad the classical instruction list with empty slots. Route selected wires through a fixed gate using controlled swaps and fresh auxiliary qubits. Do not assume controlled versions of the three gates belong to the alphabet.

## Sources

- John Watrous, *Quantum Computational Complexity*, arXiv:0804.3401v1, for the circuit model.
