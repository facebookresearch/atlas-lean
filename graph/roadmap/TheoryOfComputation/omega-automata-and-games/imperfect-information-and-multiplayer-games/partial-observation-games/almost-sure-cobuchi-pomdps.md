# Almost-sure coBüchi winning in POMDPs is undecidable

Let the input be a finite partially observable Markov decision process with rational transition probabilities, a specified initial state $s_*$ and a target set $T$. Player 1 is the controller; player 2 has only one action. Fix the allowed class of observation-based strategies to be either pure or randomized. For **each** choice of class, it is undecidable whether there exists a strategy under which the states of the play from $s_*$ eventually all belong to $T$ with probability $1$. This remains undecidable when $T$ is a union of observation blocks of the controller.

## Proof sketch

For arbitrary targets, Baier, Größer and Bertrand first replace the probabilistic Büchi automaton by an equivalent total automaton, with a transition distribution for every state and letter. Let $Q$ be its state set and $F$ its Büchi accepting set. They give all states of $Q$ one observation to form a POMDP, and take the coBüchi target $T=Q\setminus F$ in this totalized state space. A pure controller specifies an infinite input word. The word has zero Büchi acceptance probability precisely when the run eventually stays in $T$ almost surely. Their proof uses undecidability of universality for positive Büchi acceptance. Chatterjee, Doyen, Gimbert and Henzinger pass from pure to randomized control by showing that a pure observation-based strategy can attain at least the success probability of any given randomized one.

## Depends on

- [Partial-observation stochastic games](partial-observation-stochastic-games-and-qualita.md)
- [Partially observable Markov decision processes](plays-strategies-and-winning/pomdp.md)
- [Observation-based strategies of player 1](plays-strategies-and-winning/observation-based.md)
- [Pure strategies](plays-strategies-and-winning/pure-strategy.md)
- [coBüchi objectives](plays-strategies-and-winning/co-buchi.md)
- [Visibility for player 1](plays-strategies-and-winning/visible.md)
- [Almost-sure winning](plays-strategies-and-winning/almost-sure-winning.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Automata lower bounds for partially observable control](automata-lower-bounds-for-control.md)
- [Pure strategies suffice for an individual POMDP objective](pure-strategy-for-a-pomdp-objective.md)

## Sources

- K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger, [“Randomness for free”](https://doi.org/10.1016/j.ic.2015.06.003), *Information and Computation* 245 (2015), 3–16. [arXiv:1006.0673v3](https://arxiv.org/abs/1006.0673v3), §4, Theorem 7(2), Corollary 1 (coBüchi clause, including unions of observations), and the paragraph preceding it.
- C. Baier, M. Größer and N. Bertrand, [“Probabilistic ω-automata”](https://doi.org/10.1145/2108242.2108243), *Journal of the ACM* 59(1) (2012), article 1, §8.1, proof of Corollary 8.2(b) (arbitrary targets).
