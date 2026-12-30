# Model checking one-counter automata against co-flat freeze LTL is undecidable

[Existential model checking](existential-and-universal-model-checking-of-one-counter-automata.md) of [one-counter automata](one-counter-automata-with-state-labels.md) without succinct updates against [co-flat](flat-and-co-flat-freeze-ltl-formulas.md) sentences of [freeze LTL](freeze-ltl-with-order-tests.md) is [undecidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md): no algorithm decides, given a one-counter automaton $\mathcal A$ and a co-flat sentence $\varphi$, whether some infinite initialized run of $\mathcal A$ satisfies $\varphi$.

## Expansion

Bollig, Quaas and Sangnier prove this by inspecting the proof by which Demri, Lazić and Sangnier show that model checking one-counter automata against freeze LTL is undecidable (they cite Theorem 17 of the journal version): every formula that proof builds is co-flat, so the same proof applies to co-flat sentences. In arXiv:0810.5517v2, the proof of Theorem 17 reduces the halting problem of two-counter machines to model checking over finite accepting runs, with one register and the operators next and eventually only. It simulates the machine by a one-counter automaton whose states include the machine's transitions, together with one-register sentences that attach a data value to each increment and each decrement of a machine counter: a new increment takes one more than the largest value used so far by the increments of that counter, a decrement takes one more than the largest value used so far by the decrements of that counter and no more than the largest value used so far by its increments, and a zero test climbs above every value used by the increments of the tested counter and then, on the way down to $0$, checks that each value used by such an increment has also been used by a decrement of that counter. The proof of Theorem 18 adapts this to infinite accepting runs, reducing the [recurrence problem of nondeterministic two-counter machines](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md) instead.

A good expansion states this reduction for infinite runs in the setting here, where automata label their states with propositions and have no accepting states; checks that each of its sentences is co-flat; and proves that the machine has the required computation exactly when some infinite initialized run of the automaton satisfies the sentence.

## Depends on

- [One-counter automata with state labels](one-counter-automata-with-state-labels.md)
- [Freeze LTL with order tests on infinite data words](freeze-ltl-with-order-tests.md)
- [Flat and co-flat freeze LTL formulas](flat-and-co-flat-freeze-ltl-formulas.md)
- [Existential and universal model checking of one-counter automata](existential-and-universal-model-checking-of-one-counter-automata.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Recurring computations of two-counter machines are Σ¹₁-hard](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md)

## Informally uses

- [Model checking one-counter automata against freeze LTL is Σ¹₁-complete](../freeze-ltl-model-checking-over-one-counter.md)

## Sources

- B. Bollig, K. Quaas and A. Sangnier, *The complexity of flat freeze LTL*, Logical Methods in Computer Science 15(3), paper 33 (2019), doi:10.23638/LMCS-15(3:33)2019, read in arXiv:1609.06124v8, the journal version: Theorem 5.1 and its proof (§5, p. 33:18). <https://arxiv.org/abs/1609.06124v8>
- S. Demri, R. Lazić and A. Sangnier, *Model checking memoryful linear-time logics over one-counter automata*, Theoretical Computer Science 411(22–24) (2010), 2298–2316; numbering and pages of arXiv:0810.5517v2: Theorem 17 and its proof (§4, pp. 15–22) and Theorem 18 and its proof (p. 22). <https://arxiv.org/abs/0810.5517v2>
