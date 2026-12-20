# BQP is contained in QIP

In the uniform circuit model with the finite gate set used to define $\mathsf{QIP}$,
every language in $\mathsf{BQP}$ has a quantum interactive proof with zero messages:
$\mathsf{BQP} \subseteq \mathsf{QIP}$.

## Expansion

Relate the input-dependent lists of exact two-qubit gates in the linked BQP definition to
circuits over the verifier's finite gate set, generated uniformly from the input length.
The simulation must preserve the $2/3$ completeness and $1/3$ soundness bounds.

## Depends on

- [QIP for decision problems](qip-for-decision-problems.md)
- [BQP](../../complexity-classes/time-and-space-complexity-classes/bqp.md)

## Proof depends on

- [Quantum interaction semantics](quantum-interaction-semantics.md)

## Sources

- John Watrous, [*Quantum Computational Complexity*](https://arxiv.org/abs/0804.3401v1),
  arXiv:0804.3401v1 (2008), §III.2, p. 8 (gate set), §IV.1, pp. 12–13 (BQP), §VI.1,
  pp. 25–26 (QIP), and §VI.2, p. 27, paragraph after Theorem 12 (zero messages in the
  survey's common circuit model).
