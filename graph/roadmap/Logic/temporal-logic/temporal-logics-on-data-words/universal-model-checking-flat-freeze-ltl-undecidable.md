# Universal model checking of one-counter automata against flat freeze LTL is undecidable

There is no algorithm that decides whether all infinite initialized runs of a one-counter automaton satisfy a flat freeze LTL sentence.

**Theorem (Bollig, Quaas and Sangnier).** Given an ordinary one-counter automaton and a flat freeze LTL sentence $\varphi$, it is undecidable whether every infinite run from the initial state and counter value zero satisfies $\varphi$. Here ordinary means that updates add $-1$, $0$ or $1$ without leaving $\mathbb N$, and the only counter guard tests for zero. The flat-fragment convention is the one stated on the companion page: negating a co-flat sentence gives a flat sentence. If there are no infinite initialized runs, the universal condition is vacuously true.

## Depends on

- [Formulas of linear temporal logic](../linear-temporal-logic/formula.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [Existential model checking of one-counter automata against co-flat freeze LTL is undecidable](existential-model-checking-of-co-flat-freeze-ltl.md)

## Proof depends on

None.

## Proof sketch

Negating the input formula turns "some run satisfies the co-flat sentence $\phi$" into the negation of "every run satisfies the flat sentence $\neg\phi$", so a decision procedure for universal model checking against flat sentences would decide existential model checking against co-flat ones.

## Sources

- B. Bollig, K. Quaas and A. Sangnier, "The complexity of flat freeze LTL", *Logical Methods in Computer Science* 15(3), paper 33, 2019, doi:[10.23638/LMCS-15(3:33)2019](https://doi.org/10.23638/LMCS-15(3:33)2019); read in arXiv:1609.06124v8 ([arXiv](https://arxiv.org/abs/1609.06124v8)): Definitions 2.1, 2.2 and 2.3 (one-counter automata, freeze LTL and its flat fragment), and Theorems 5.1 and 5.2 with their proofs in Section 5 (universal model checking).
