# Automata lower bounds for partially observable control

The automata input to the qualitative POMDP lower bounds concerns **infinite words**, not a cut point on finite words. Baier, Größer and Bertrand first replace a finite probabilistic Büchi automaton by an equivalent **total** one: every state and input letter has a transition distribution. Write $Q$ for the state set after this step. On each infinite word the total automaton induces a probability measure on infinite runs. For $F\subseteq Q$, positive Büchi acceptance means that infinitely many visits to $F$ have positive probability; almost-sure coBüchi acceptance means that eventually staying in $F$ has probability one.

An expansion should distinguish three steps:

- Record the undecidability of emptiness for each of these two languages. For the coBüchi target $F$, Baier, Größer and Bertrand use universality of the positive Büchi language with accepting set $Q\setminus F$, taking the complement in the totalized state space.
- Relate an infinite word to a pure strategy by making all states in $Q$ one observation of a POMDP. At every step the controller chooses a letter and receives no information about the automaton state. The probability of the relevant run event on the word agrees with its probability under that strategy.
- Treat the restriction to targets that are unions of the controller's observation blocks separately. It is this restriction that appears in Corollary 1 of *Randomness for free*, in addition to the result for arbitrary targets.

## Depends on

- [Partially observable Markov decision processes](plays-strategies-and-winning/pomdp.md)
- [Pure strategies](plays-strategies-and-winning/pure-strategy.md)
- [Observation-based strategies of player 1](plays-strategies-and-winning/observation-based.md)
- [Büchi objectives](plays-strategies-and-winning/buchi.md)
- [coBüchi objectives](plays-strategies-and-winning/co-buchi.md)
- [Visibility for player 1](plays-strategies-and-winning/visible.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- C. Baier, N. Bertrand and M. Größer, [“On decision problems for probabilistic Büchi automata”](https://doi.org/10.1007/978-3-540-78499-9_21), *FoSSaCS 2008*, LNCS 4962, 287–301, §§1 and 3, especially Corollary 3; C. Baier, M. Größer and N. Bertrand give the two reductions in [“Probabilistic ω-automata”](https://doi.org/10.1145/2108242.2108243), *Journal of the ACM* 59(1) (2012), article 1, §§7 and 8.1, proof of Corollary 8.2.
- K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger, [“Randomness for free”](https://doi.org/10.1016/j.ic.2015.06.003), *Information and Computation* 245 (2015), 3–16. [arXiv:1006.0673v3](https://arxiv.org/abs/1006.0673v3), §4, Corollary 1 and the paragraph preceding it (automata emptiness and the visible-target restriction).
