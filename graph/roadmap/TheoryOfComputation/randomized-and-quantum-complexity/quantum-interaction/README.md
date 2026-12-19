# Quantum interaction semantics

A quantum verifier and a prover keep their own memory between messages. For example, in the six-message interaction in Watrous’s Figure 11, the verifier sends messages 1, 3, and 5; the prover sends messages 2, 4, and 6. The verifier's fourth circuit reads the last reply and produces its decision, not a seventh message.

- [Turns in a quantum interaction](turns.md)
- [Acceptance probability for a fixed prover](acceptance-probability.md)
- [Value of a quantum verifier](verifier-value.md)
- [Classical communication on a message register](classical-messages.md)

The acceptance probability refers to one pair of strategies on one input. The value fixes the verifier and input but allows the prover to choose its strategy and private memory. Classical protocols are included by running the classical verifier and using classical communication in both directions; a classical message may be random and correlated with private memory.

## Sources

- J. Watrous, “Quantum computational complexity,” *Encyclopedia of Complexity and Systems Science*, Springer, 2009, [arXiv:0804.3401v1](https://arxiv.org/abs/0804.3401v1), §§VI.1–2, Figure 11 (six-message example and simulation of classical interactive proofs).
- S. Aaronson, [*Quantum Complexity Theory*, Lecture 17](https://ocw.mit.edu/courses/6-845-quantum-complexity-theory-fall-2010/resources/mit6_845f10_lec17/), §2, Figure 1 and the paragraph on classical protocols (Arthur and Merlin exchange quantum messages).
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, [§2.2.3](https://cs.uwaterloo.ca/~watrous/TQI/TQI.2.pdf), equations (2.162) and (2.170) (classical communication and classical–quantum correlations).
