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

## Expansion

A ready proof chain needs a settled planned page for the model-specific well-quasi-order on finite labelled trees and
forests of bounded depth used by the reduction. Appendix B defines its order through label- and
predecessor-preserving tree homomorphisms, cites Meyer 2008, Lemma 7, for the well-quasi-order, and separately says
that decidability of the order can be checked through injections. It also constructs the effective predecessor basis.
The two generic well-structured-transition-system pages above do not supply this bounded-depth labelled-forest
result or reconcile those precise relations. Until that prerequisite and the effective predecessor-basis construction
are represented, this page is not a ready formalization task.

## Sources

- Conrad Cotton-Barratt, Andrzej S. Murawski and C.-H. Luke Ong, "Weak and Nested Class Memory Automata", in *Language and Automata Theory and Applications (LATA 2015)*, Lecture Notes in Computer Science 8977, pp. 188–199, 2015, doi:[10.1007/978-3-319-15579-1_14](https://doi.org/10.1007/978-3-319-15579-1_14), Theorem 9 and its proof. The detailed construction is Appendix B of arXiv:1409.1136v2 ([arXiv](https://arxiv.org/abs/1409.1136v2)); that appendix is not part of the refereed version.
- Roland Meyer, "On Boundedness in Depth in the $\pi$-Calculus", in *Fifth IFIP International Conference on Theoretical Computer Science (TCS 2008)*, IFIP International Federation for Information Processing 273, pp. 477–489, 2008, doi:[10.1007/978-0-387-09680-3_32](https://doi.org/10.1007/978-0-387-09680-3_32): Lemma 7, as cited by Appendix B for the bounded-depth labelled-tree well-quasi-order.
