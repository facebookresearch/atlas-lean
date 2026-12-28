# Satisfiability of MTL over dense time is Σ¹₁-hard

All formulas are interpreted over timed words on $\mathbb R_{\ge 0}$ with the continuous semantics of [MTL](metric-temporal-logic.md), and a timed word is a *model* of $\varphi$ if $\varphi$ holds at time $0$. A formula is *satisfiable* if it has a model over some finite set of propositions that contains those of the formula.

There is an algorithm that constructs from every [nondeterministic two-counter machine](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md) $N$ an MTL formula $\varphi_N$, whose intervals have endpoints $0$, $1$ and $\infty$ only, such that $\varphi_N$ is satisfiable if and only if $N$ has a recurring computation.

Consequently the set of satisfiable MTL formulas over dense time, coded by natural numbers, is $\Sigma^1_1$-hard. In particular it is not in the arithmetical hierarchy.

## Depends on

- [Metric temporal logic](metric-temporal-logic.md)
- [$\Sigma^1_n$-hardness under injective reductions](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/is-analytical-sigma-hard.md)
- [Recurring computations of two-counter machines are Σ¹₁-hard](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md), for the machines and their recurring computations

## Proof depends on

- [Recurring computations of two-counter machines are Σ¹₁-hard](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md)

## Expansion

A good expansion gives pages for:

- the encoding of a configuration in the time interval $[i, i+1)$, with one event at time $i$ for the instruction and as many events of two further kinds in $(i, i+1)$ as the two counters say;
- the formulas for copying, adding and removing one such event between consecutive unit intervals.

## Sources

- C. A. Furia and P. Spoletini, *Bounded Variability of Metric Temporal Logic*, in 21st International Symposium on Temporal Representation and Reasoning (TIME 2014), IEEE, 2014, 155–163, <https://doi.org/10.1109/TIME.2014.18>, Section 3, in the numbering of arXiv:1306.2141v2 (not read; unverified), for the continuous semantics, and for the attribution of the $\Sigma^1_1$-hardness of this problem to R. Alur and T. A. Henzinger, *Real-time logics: complexity and expressiveness*, Information and Computation 104 (1993).

The reduction for the continuous semantics is derived here.
