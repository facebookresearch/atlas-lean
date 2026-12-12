# Emptiness of weak nested data class memory automata is decidable

There is an algorithm that, given a weak [nested data class memory automaton](nested-data-class-memory-automata.md),
decides whether its language is empty.

For a fixed level, a reachable class memory function has finite, ancestor-closed support. After adjoining one
artificial root, its shape up to renaming data values is therefore a finite state-labelled tree of bounded depth. Pair
this tree with the control state and order two such pairs with the same control state by a label- and
predecessor-preserving tree homomorphism. The source shows that this is a well-quasi-order, that transitions are
upward compatible, that the order is decidable, and that predecessor bases are effective. Weakness makes acceptance
depend only on the global control state, so the accepting configurations are upward closed and emptiness reduces to
coverability in this well-structured transition system.

## Depends on

- [Nested data class memory automata](nested-data-class-memory-automata.md)

## Proof depends on

- [Well-structured transition systems](../../../Logic/temporal-logic/timed-and-infinite-state-verification/well-structured-transition-systems.md)
- [Coverability is decidable for well-structured transition systems](../../../Logic/temporal-logic/timed-and-infinite-state-verification/coverability-is-decidable-for-well-structured.md)

## Sources

- C. Cotton-Barratt, A. S. Murawski and C.-H. L. Ong, "Weak and Nested Class Memory Automata", in *Language and Automata Theory and Applications (LATA 2015)*, Lecture Notes in Computer Science 8977, pp. 188–199, 2015, doi:[10.1007/978-3-319-15579-1_14](https://doi.org/10.1007/978-3-319-15579-1_14). Read in arXiv:1409.1136v2 ([arXiv](https://arxiv.org/abs/1409.1136v2)), Theorem 9 and Appendix B.
