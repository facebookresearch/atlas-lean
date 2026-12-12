# Positive Büchi winning in POMDPs is undecidable

Let the input be a finite partially observable Markov decision process with rational transition probabilities, a specified initial state $s_*$ and a target set $T$. Player 1 is the controller; player 2 has only one action. For pure observation-based control, it is undecidable whether some strategy makes the play from $s_*$ visit $T$ infinitely often with strictly positive probability. The same decision problem for randomized observation-based control is undecidable. Both statements hold even when $T$ is a union of the controller's observation blocks.

## Proof sketch

For arbitrary targets, Baier, Größer and Bertrand first replace the probabilistic Büchi automaton by an equivalent total automaton, with a transition distribution for every state and letter. They form a POMDP by giving all states of this total automaton the same observation and use its Büchi accepting set as $T$. A pure controller then specifies an infinite word of input letters. The probability of visiting $T$ infinitely often is the Büchi acceptance probability of that word. A decision procedure for existence of a positive winning pure strategy would therefore decide nonemptiness under positive acceptance. Chatterjee, Doyen, Gimbert and Henzinger use purification to give the same lower bound for randomized observation-based control.

## Depends on

- [Partial-observation stochastic games](partial-observation-stochastic-games-and-qualita.md)
- [Partially observable Markov decision processes](plays-strategies-and-winning/pomdp.md)
- [Observation-based strategies of player 1](plays-strategies-and-winning/observation-based.md)
- [Pure strategies](plays-strategies-and-winning/pure-strategy.md)
- [Büchi objectives](plays-strategies-and-winning/buchi.md)
- [Visibility for player 1](plays-strategies-and-winning/visible.md)
- [Positive winning](plays-strategies-and-winning/positive-winning.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Automata lower bounds for partially observable control](automata-lower-bounds-for-control.md)
- [Pure strategies suffice for an individual POMDP objective](pure-strategy-for-a-pomdp-objective.md)

## Sources

- K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger, [“Randomness for free”](https://doi.org/10.1016/j.ic.2015.06.003), *Information and Computation* 245 (2015), 3–16. [arXiv:1006.0673v3](https://arxiv.org/abs/1006.0673v3), §4, Theorem 7(2), Corollary 1 (Büchi clause, including unions of observations), and the paragraph preceding it.
- C. Baier, M. Größer and N. Bertrand, [“Probabilistic ω-automata”](https://doi.org/10.1145/2108242.2108243), *Journal of the ACM* 59(1) (2012), article 1, §8.1, proof of Corollary 8.2(a) (arbitrary targets).
