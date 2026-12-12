# Emptiness of weak nested data class memory automata is decidable

There is an algorithm that, given a weak [nested data class memory automaton](nested-data-class-memory-automata.md),
decides whether its language is empty.

The source proves this through an effective reduction to coverability in a well-structured transition system. Its
full predecessor-basis argument appears only in Appendix B of arXiv:1409.1136v2, not in the refereed LATA text.

## Depends on

- [Nested data class memory automata](nested-data-class-memory-automata.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Well-structured transition systems](../../../Logic/temporal-logic/timed-and-infinite-state-verification/well-structured-transition-systems.md)
- [Coverability is decidable for well-structured transition systems](../../../Logic/temporal-logic/timed-and-infinite-state-verification/coverability-is-decidable-for-well-structured.md)

## Sources

- C. Cotton-Barratt, A. S. Murawski and C.-H. L. Ong, "Weak and Nested Class Memory Automata", in *Language and Automata Theory and Applications (LATA 2015)*, Lecture Notes in Computer Science 8977, pp. 188–199, 2015, doi:[10.1007/978-3-319-15579-1_14](https://doi.org/10.1007/978-3-319-15579-1_14), Theorem 9 and its proof. The detailed construction is Appendix B of arXiv:1409.1136v2 ([arXiv](https://arxiv.org/abs/1409.1136v2)); that appendix is not part of the refereed version.
