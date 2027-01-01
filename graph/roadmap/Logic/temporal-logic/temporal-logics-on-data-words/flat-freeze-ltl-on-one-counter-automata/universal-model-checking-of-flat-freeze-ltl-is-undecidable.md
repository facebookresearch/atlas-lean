# Universal model checking of one-counter automata against flat freeze LTL is undecidable

[Universal model checking](existential-and-universal-model-checking-of-one-counter-automata.md) of [one-counter automata](one-counter-automata-with-state-labels.md) without succinct updates against [flat](flat-and-co-flat-freeze-ltl-formulas.md) sentences of [freeze LTL](freeze-ltl-with-order-tests.md) is [undecidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md): no algorithm decides, given a one-counter automaton $\mathcal A$ and a flat sentence $\varphi$, whether every infinite initialized run of $\mathcal A$ satisfies $\varphi$.

## Remarks

The source's claims beyond the statement above. The source derives this theorem from the [undecidability of existential model checking against co-flat sentences](co-flat-freeze-ltl-model-checking-is-undecidable.md) by negating the input sentence (§5, p. 33:18). It contrasts the theorem with the [NEXPTIME-completeness of existential model checking against flat sentences](flat-freeze-ltl-model-checking-is-nexptime-complete.md), for one-counter automata with or without succinct updates (Theorem 4.9 and §5, p. 33:18).

## Depends on

- [One-counter automata with state labels](one-counter-automata-with-state-labels.md)
- [Freeze LTL with order tests on infinite data words](freeze-ltl-with-order-tests.md)
- [Flat and co-flat freeze LTL formulas](flat-and-co-flat-freeze-ltl-formulas.md)
- [Existential and universal model checking of one-counter automata](existential-and-universal-model-checking-of-one-counter-automata.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Model checking one-counter automata against co-flat freeze LTL is undecidable](co-flat-freeze-ltl-model-checking-is-undecidable.md)

## Sources

- B. Bollig, K. Quaas and A. Sangnier, *The complexity of flat freeze LTL*, Logical Methods in Computer Science 15(3), paper 33 (2019), doi:10.23638/LMCS-15(3:33)2019, read in arXiv:1609.06124v8, the journal version: Theorem 5.2 and its proof (§5, p. 33:18); Theorem 4.9 (§4.2, p. 33:18). <https://arxiv.org/abs/1609.06124v8>
