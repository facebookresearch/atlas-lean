# A one-dimensional convergent automaton with an uncomputable limit

A convergent cellular automaton in dimension one can converge, from a computable configuration, to a configuration that is not computable.

**Theorem (Ollinger and Theyssier).** There are a one-dimensional [convergent](convergent-cellular-automata.md) cellular automaton $F$ on $Q^{\mathbb Z}$ and a computable configuration $c\in Q^{\mathbb Z}$ such that the limit configuration $F^\omega(c)$ is not computable.

The proof takes the [convergent automaton that marks the halting set](convergent-marking-of-the-halting-set.md): if $F^\omega(c)$ were computable, reading it at the computable positions $p(n)$ would decide the halting set. In dimension one this needs an automaton that is not bounded-change, since [bounded-change automata have computable limits](one-dimensional-bounded-change-limits-computable.md) from computable configurations.

## Depends on

- [Convergent cellular automata](convergent-cellular-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A convergent automaton that marks the halting set in its limit](convergent-marking-of-the-halting-set.md)
- [The halting problem is undecidable by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)

## Sources

- Nicolas Ollinger and Guillaume Theyssier, [“Freezing, Bounded-Change and Convergent Cellular Automata”](https://doi.org/10.46298/dmtcs.5734), *DMTCS* 24(1) (2022), [arXiv:1908.06751v4](https://arxiv.org/abs/1908.06751v4), Theorem 9 and its proof, Section 5.2, pp. 31–33, and Theorem 8, Section 5.1, p. 26.
