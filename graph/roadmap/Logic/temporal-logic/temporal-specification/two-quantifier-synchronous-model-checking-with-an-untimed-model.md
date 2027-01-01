# Two trace quantifiers make synchronous model checking against untimed models undecidable

Use the synchronous mode of the [finite timed HyperMTL model-checking judgment](finite-timed-hypermtl-model-checking.md). An *untimed* model is a timed automaton without clocks. A *metric interval automaton* is a one-clock timed automaton in which no guard is satisfied by exactly one clock value and every transition with a guard other than $\top$ resets the clock. An assignment of two traces with the same event timestamps is read as one timed word over $2^{AP}\times2^{AP}$.

There is an algorithm that sends every [deterministic channel machine](../model-checking-and-infinite-state-verification/timed-and-infinite-state-verification/metric-temporal-logic-and-mitl-synthesis/deterministic-channel-machines.md) $\mathcal S$ to an untimed model $\mathcal A$ and a quantifier-free formula $\psi$ in two trace variables $\pi_a,\pi_b$ such that

1. some metric interval automaton, whose guards compare the clock with the constant $1$ only, accepts exactly the assignments of two traces with the same event timestamps that satisfy $\psi$ at time $0$;
2. $\mathcal S$ has a halting computation if and only if $\mathcal A$ satisfies $\exists\pi_a\,\forall\pi_b\,\psi$ in the synchronous mode.

So no algorithm decides the synchronous model-checking judgment for untimed models and formulas $\exists\pi_a\,\forall\pi_b\,\psi$ whose quantifier-free part $\psi$ has the property in 1.

## Depends on

- [Model checking a finite timed automaton against HyperMTL](finite-timed-hypermtl-model-checking.md)
- [Pointwise truth of finite HyperMTL matrices](asynchronous-extensions-of-hyperltl/finite-hypermtl-pointwise-matrix-truth.md)
- [Deterministic channel machines](../model-checking-and-infinite-state-verification/timed-and-infinite-state-verification/metric-temporal-logic-and-mitl-synthesis/deterministic-channel-machines.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Timed automata over finite timed words](../../../TheoryOfComputation/omega-automata-and-games/timed-automata/decision-problems-for-timed-languages/timed-automata-over-finite-timed-words.md)

## Proof depends on

- [Unit-delay timings of the runs of a channel](../model-checking-and-infinite-state-verification/timed-and-infinite-state-verification/metric-temporal-logic-and-mitl-synthesis/unit-delay-timings-of-channel-runs.md)
- [Halting for deterministic channel machines is undecidable](../model-checking-and-infinite-state-verification/timed-and-infinite-state-verification/metric-temporal-logic-and-mitl-synthesis/halting-for-deterministic-channel-machines-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

A good expansion gives a page to the model, whose traces are the sequences of actions along the control graph of $\mathcal S$ and probe traces with two marked events, and one to the five kinds of probes, each of which tests one timing condition for the pair of its marked events.

## Sources

- H.-M. Ho, R. Zhou and T. M. Jones, *On Verifying Timed Hyperproperties*, TIME 2019, LIPIcs 147, article 20, <https://doi.org/10.4230/LIPIcs.TIME.2019.20>, §5, Proposition 19, p. 20:15, for the undecidability with a prefix $\exists^*\forall^*$ (not read; unverified). The reduction given here, with two quantifiers, and its proof are derived here.
