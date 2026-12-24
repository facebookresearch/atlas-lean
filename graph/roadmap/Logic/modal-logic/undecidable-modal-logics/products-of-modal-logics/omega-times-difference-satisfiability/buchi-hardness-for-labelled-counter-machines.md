# The Büchi problem is Σ¹₁-hard even for two counters and at most two transitions per state

The [Büchi problem](buchi-problem-for-counter-machines.md) for [counter machines given by labelled transitions](counter-machines-given-by-labelled-transitions.md) is [$\Sigma^1_1$-hard](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md) under many-one reductions. This holds even when there are exactly two counters, the designated state is the initial state, and each state has one or two outgoing transitions. The restricted problem consists of the codes of yes-instances satisfying all these restrictions.

There is a computable map taking each nondeterministic two-counter program with instructions $1,\ldots,m$ and $t$ conditional jumps to such a machine with initial state $1$ and at most $m+t$ states, including all the instruction labels. Here $m\geq 1$. Each instruction is an update or a conditional jump. An update adds or subtracts one on a single counter, with subtraction enabled only at positive values, and chooses one of two target labels. A jump selects a target according to whether a given counter is zero, changing neither counter.

In every infinite [reliable computation](reliable-computations-of-a-counter-machine.md) of the translation, successive visits to the set of instruction labels are one or two transitions apart, and there are infinitely many such visits. Keeping just the configurations at these visits gives a bijection onto the infinite program computations from instruction $1$ with both counters zero. The bijection preserves and reflects infinitely many visits to each instruction, including $1$. Both programs and machine–state pairs have natural-number codes with computable encoding, validity test and decoding.

## Depends on

- [Counter machines given by labelled transitions](counter-machines-given-by-labelled-transitions.md)
- [Reliable computations of a counter machine](reliable-computations-of-a-counter-machine.md)
- [The Büchi problem for counter machines](buchi-problem-for-counter-machines.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Recurring computations of two-counter machines are Σ¹₁-hard](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md)
- [Turing computable equals recursive](../../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md)

## Expansion

The prerequisites are a computable translation with the stated state and transition bounds, a bijection between single program steps and segments between successive visits to instruction labels, and transitivity of many-one reducibility (`ManyOneReducible.trans` in Mathlib).

## Sources

The bounded translation and the hardness result with these restrictions are derived here. The following credits are for the conventions of the linked pages only:

- R. Alur and D. L. Dill, "A theory of timed automata", *Theoretical Computer Science* 126(2):183–235, 1994, Section 5.1 (not read; unverified), for two-counter programs and recurrence.
- C. Hampson, *Two-dimensional modal logics with difference relations*, PhD thesis, King's College London, February 2016, Section 8.1, pp. 104–106 (not read; unverified), for labelled transitions, reliable computations and the Büchi problem.
