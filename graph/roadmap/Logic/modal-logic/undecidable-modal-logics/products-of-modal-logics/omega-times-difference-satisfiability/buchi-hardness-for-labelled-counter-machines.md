# The Büchi problem is Σ¹₁-hard even for two counters and at most two transitions per state

The [Büchi problem](buchi-problem-for-counter-machines.md) for [counter machines given by labelled transitions](counter-machines-given-by-labelled-transitions.md) is [$\Sigma^1_1$-hard](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md) under many-one reductions. This holds even when there are exactly two counters, the designated state is the initial state, and each state has one or two outgoing transitions. The restricted problem consists of the codes of yes-instances satisfying all these restrictions.

## Depends on

- [Counter machines given by labelled transitions](counter-machines-given-by-labelled-transitions.md)
- [Reliable computations of a counter machine](reliable-computations-of-a-counter-machine.md)
- [The Büchi problem for counter machines](buchi-problem-for-counter-machines.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Recurring computations of two-counter machines are Σ¹₁-hard](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md)
- [A two-counter program as a counter machine with labelled transitions](labelled-counter-machine-of-a-two-counter-program.md)
- [Many-one reducibility is transitive](../../../../../TheoryOfComputation/degrees-and-hierarchies/many-one-reducible-trans.md)
- [Turing computable equals recursive](../../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md)

## Expansion

The reduction for programs and the translation of programs have pages of their own, listed above. It remains to look for a published form of the hardness result with these restrictions on the machines.

## Sources

The hardness result with these restrictions is derived here. The following credits are for the conventions of the linked pages only:

- R. Alur and D. L. Dill, "A theory of timed automata", *Theoretical Computer Science* 126(2):183–235, 1994, Section 5.1 (not read; unverified), for two-counter programs and recurrence.
- C. Hampson, *Two-dimensional modal logics with difference relations*, PhD thesis, King's College London, February 2016, Section 8.1, pp. 104–106 (not read; unverified), for labelled transitions, reliable computations and the Büchi problem.
