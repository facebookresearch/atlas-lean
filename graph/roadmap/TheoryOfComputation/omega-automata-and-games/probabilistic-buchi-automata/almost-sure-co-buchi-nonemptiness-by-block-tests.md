# Almost-sure co-Büchi nonemptiness by block tests

Given a rational finite-word probabilistic automaton $A$ on $\Sigma$ with a single initial state, add a fresh separator $\#$ to the alphabet. A completed block consists of the letters since the previous separator (or the start) up to but excluding the current separator. Empty blocks are allowed.

Choose one of two branches initially with equal probabilities. A run accepts if it makes only finitely many bad transitions.

- In the first branch reset $A$ at every separator, marking a transition bad exactly when the separator finds a nonaccepting state.
- In the second branch, while idle, toss a fair coin on every letter, separators included. On heads begin waiting for a separator strictly later than that letter. While waiting, mark each nonseparator bad. The first subsequent separator ends the wait and puts the run in a permanent good sink. All unspecified transitions are good.

Some infinite input is accepted with probability one if and only if $\sup_{u\in\Sigma^*}P_A(u)=1$. Consequently nonemptiness under almost-sure co-Büchi semantics is undecidable for rational automata. Transition marks can equivalently be stored in a state bit.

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
- [First Borel–Cantelli lemma](../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Expansion

Rule out finitely many separators with the waiting branch. For a value below one, show that for every fixed block index the probability of success from then on is zero.

## Sources

Derived here from finite-word gap amplification. For the quantitative problem see K. Chatterjee, L. Doyen and T. A. Henzinger, *Probabilistic Weighted Automata*, arXiv:0909.1647v1, Theorem 10.
