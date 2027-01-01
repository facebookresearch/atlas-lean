# BQP is contained in QIP

In the uniform circuit model with the finite gate set used to define $\mathsf{QIP}$,
every language in $\mathsf{BQP}$ has a quantum interactive proof with zero messages:
$\mathsf{BQP} \subseteq \mathsf{QIP}$.

## Expansion

Check the source for the finite gate and uniformity conventions. First reduce the encoded circuit error to at most $1/8$. It remains to compile the input-dependent lists of exact two-qubit gates in polynomial time to lists over the verifier's finite unitary alphabet, with polynomial workspace and additive acceptance error at most $1/8$. Account for the bit lengths of the rational entries and any auxiliary qubits. The length-uniform execution step below assumes such lists are already available; it does not establish the approximation algorithm. The combined error is then at most $1/4$, enough for both original thresholds.

## Depends on

- [QIP for decision problems](qip-for-decision-problems.md)
- [BQP](../../complexity-classes/time-and-space-complexity-classes/bqp.md)

## Proof depends on

- [Quantum interaction semantics](quantum-interaction-semantics.md)
- [BQP error reduction](bqp-error-reduction.md)
- [Executing input-dependent lists of verifier gates with a length-uniform circuit](executing-classically-selected-verifier-gates.md)

## Sources

- John Watrous, [*Quantum Computational Complexity*](https://arxiv.org/abs/0804.3401v1),
  arXiv:0804.3401v1 (2008), §III.2, p. 8 (gate set), §IV.1, pp. 12–13 (BQP), §VI.1,
  pp. 25–26 (QIP), and §VI.2, p. 27, paragraph after Theorem 12 (zero messages in the
  survey's common circuit model).
