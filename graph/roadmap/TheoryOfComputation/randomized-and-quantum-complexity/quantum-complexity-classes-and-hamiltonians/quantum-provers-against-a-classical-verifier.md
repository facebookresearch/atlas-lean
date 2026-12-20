# Quantum provers against a classical verifier

Fix a classical interactive game with one verifier and one prover. They exchange a fixed finite
number of messages of prescribed lengths in alternation, ending with a message to the verifier
if there are any messages. The parties have independent private randomness. A classical prover
chooses its replies from the history of messages and its own random choices.

In the quantum interaction, keep the verifier classical: it reads incoming messages in the
computational basis, updates its classical memory by the original rule and sends each outgoing
bit string as a basis state. The verifier enforces dephasing at the message interface; the
prover need not dephase its private memory.

For every compatible quantum prover, the probability that this verifier accepts is at most the
optimal acceptance probability of a classical prover in the original game. The bound ranges over
quantum strategies with arbitrary channels and arbitrary finite private memory.

## Depends on

- [Quantum interaction semantics](quantum-interaction-semantics.md)
- [Quantum channel](../../../QuantumInformation/quantum-operations/quantum-channel.md)
- [Positive-operator-valued measurements and the Born rule](../../../QuantumInformation/quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Sources

- Thomas Vidick and John Watrous, [*Quantum Proofs*](https://arxiv.org/abs/1610.01664v1),
  *Foundations and Trends in Theoretical Computer Science* 11(1–2) (2015), arXiv:1610.01664v1,
  §4.1.1, pp. 67–69 (single-prover games), and §4.1.3, p. 74, paragraph preceding (4.10)
  (the bound against classical verifiers).
- John Watrous, [*Quantum Computational Complexity*](https://arxiv.org/abs/0804.3401v1),
  arXiv:0804.3401v1 (2008), §II.2, p. 6, §III.2, Figure 4, p. 9, and §IV.3, Figure 7,
  p. 14 (dephasing and classical operations in quantum circuits).
