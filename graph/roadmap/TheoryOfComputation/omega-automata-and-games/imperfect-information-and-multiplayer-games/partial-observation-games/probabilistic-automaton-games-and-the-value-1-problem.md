# Probabilistic automaton games and the value-1 problem

A *probabilistic automaton game* (PA game) is a concurrent reachability game with imperfect information, in the sense of [partial-observation stochastic games](partial-observation-stochastic-games-and-qualita.md), with the following properties. Eve is blind: all states look the same to her, so that her observation-based strategies are functions of the sequence of observations, that is, of the number of moves played. Adam has no impact on the game: his set of actions is a singleton. There is a special action $\sharp$ that Eve can play at any time and that leads, depending on the current state, either to a final sink state or to a non-final sink state; the final sink state is the only final state. Play starts in a non-sink state, every action other than $\sharp$ keeps it among the non-sink states, and only $\sharp$ enters one of the two sinks, both of which are terminal. Intuitively, Eve plays a sequence of actions and then declares by $\sharp$ that she stops, and she wins if she stopped in a state that leads to the winning sink. A pure strategy with positive win probability must eventually play $\sharp$. Up to the first $\sharp$ its play is a finite word followed by the stop action. Its win probability is the probability that the word is accepted by the [probabilistic automaton](../../../automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md) on finite words whose states and transitions are those of the game.

**Lemma.** For a given PA game, it is undecidable whether Eve has, for each $0 < \varepsilon < 1$, a pure strategy that wins with probability $p$ such that $1 - \varepsilon < p < 1$.

## Depends on

- [Partial-observation stochastic games](partial-observation-stochastic-games-and-qualita.md)
- [Probabilistic automata and cut-point languages](../../../automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The value-1 problem for probabilistic automata is undecidable](../../../automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/value-1-problem-for-probabilistic-automata.md)

To enforce the strict upper bound, use a fresh separator and padding letter. Accept only inputs consisting of an original word $w$, the separator and $m\ge1$ padding letters. At the separator remember whether the original automaton accepts; on the padding, independently toss one fair coin per letter and require at least one success. A finite state records whether this has happened, and malformed inputs are rejected. The resulting acceptance probability is $p(w)(1-2^{-m})<1$. Its supremum is one exactly when the original supremum is one: it never exceeds $p(w)$ and tends to $p(w)$ as $m$ grows. In the game a pure strategy plays one stopping word and wins with its acceptance probability, or never stops and wins with probability zero.

## Sources

- A. Carayol, C. Löding and O. Serre, "Pure strategies in imperfect information stochastic games", *Fundamenta Informaticae* 160(4):361–384, 2018, doi:10.3233/FI-2018-1687; read in arXiv:1506.09140v2, Section 3 (p. 6): the definition of probabilistic automaton games and Lemma 1, which the source says follows directly from the undecidability of the value 1 problem for probabilistic automata (H. Gimbert and Y. Oualhadj, "Probabilistic automata on finite words: decidable and undecidable problems", *ICALP 2010*, LNCS 6199, pp. 527–538, not read here).
