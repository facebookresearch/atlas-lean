# An undecidable value gap for probabilistic automata with 62 states

**Lemma (Elkouss and Pérez-García, Lemma 1).** For each rational $\lambda\in(0,1]$, there is an explicit family $\mathcal T_\lambda$ of rational probabilistic finite automata with five input letters and 62 states. Each automaton has a designated initial state, a letter that leaves the state unchanged, and a letter that resets it to that initial state. Its value, the supremum of the acceptance probabilities of all finite input words, is either at least $\lambda$ or at most $\lambda/2$.

No algorithm, given an automaton from $\mathcal T_\lambda$ by its finite rational description, halts on every such input and correctly distinguishes the two cases.

## Depends on

- [Probabilistic automata and cut-point languages](../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Sources

- D. Elkouss and D. Pérez-García, “Memory effects can make the transmission capability of a communication channel uncomputable,” Nature Communications 9 (2018), article 1149, https://doi.org/10.1038/s41467-018-03428-0; arXiv:1601.06101v3, Methods, Lemma 1 and equations (3)–(5), and Supplementary Note 1, the paragraph following equation (13) for the designated initial state. The authors credit Gimbert and Oualhadj for the underlying result.
