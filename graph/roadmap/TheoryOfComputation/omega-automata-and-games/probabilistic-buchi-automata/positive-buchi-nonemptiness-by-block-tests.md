# Positive Büchi nonemptiness by block tests

Given a rational finite-word probabilistic automaton $A$ on $\Sigma$ with a single initial state, add a fresh separator $\#$ to the alphabet. A completed block consists of the letters since the previous separator (or the start) up to but excluding the current separator. Empty blocks are allowed.

Run $A$ on each block. On a separator in an accepting state, reset to the initial state and mark that transition. On a separator in any other state enter an unmarked absorbing sink. Mark no other transitions.

Some infinite input has positive probability of infinitely many marked transitions if and only if $\sup_{u\in\Sigma^*}P_A(u)=1$. Consequently nonemptiness under positive Büchi semantics is undecidable for rational automata. A transition mark can be stored in one extra bit of the destination state, overwritten on every step.

## Depends on

- [Büchi acceptance condition](../emptiness-of-b-chi-automata/mem-language-iff.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Probabilistic Büchi automata](regularity-of-probabilistic-weak-automata.md): use the general automaton definition, without the weakness restriction.
- [Finite-word probabilistic automata and their value](../../automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md)

## Proof depends on

- [Undecidability for a rational finite-word automaton at a fixed cut-point](../../automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/undecidability-of-emptiness-for-probabilistic-automata.md): strict threshold $1/2$.
- [Gap amplification for probabilistic automata](../../automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/probabilistic-automata/gap-amplification-for-probabilistic-automata.md)
- [Decidability transfers along mapping reductions](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [The geometric series](../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)
- [Convergence of powers to zero](../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/tendsto-pow-at-top-nhds-zero-iff.md)

## Expansion

Bound the probability of any failed block by summing first-failure probabilities. For the opposite direction use the bound on surviving the first $n$ separators.

## Sources

Derived here from finite-word gap amplification. For the quantitative problem see K. Chatterjee, L. Doyen and T. A. Henzinger, *Probabilistic Weighted Automata*, arXiv:0909.1647v1, Theorem 7, first clause.
