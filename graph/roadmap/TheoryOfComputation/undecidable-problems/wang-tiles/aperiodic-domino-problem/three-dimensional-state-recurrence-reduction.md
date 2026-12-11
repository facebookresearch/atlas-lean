# State Recurrence reduces to the three-dimensional sofic aperiodic domino problem

There is a computable many-one reduction that takes a nondeterministic Turing machine $M$ and one of its states $q_0$ to a presentation of a $\mathbb Z^3$ sofic subshift $Y_3$. The subshift contains a configuration with no nonzero period if and only if some run of $M$ on the empty input visits $q_0$ infinitely often.

## Depends on

- [State Recurrence on the empty input](state-recurrence.md)
- [The aperiodic domino problem](aperiodic-domino-problem.md)
- [Mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [The three-dimensional sofic construction and its slice periods](sofic-recurrence-construction.md)
- [Aperiodicity detects the recurring state of the encoded run](aperiodicity-detects-state-recurrence.md)

## Sources

- Antonin Callard and Benjamin Hellouin de Menibus, [*The Aperiodic Domino Problem in Higher Dimension*](https://doi.org/10.4230/LIPIcs.STACS.2022.19), STACS 2022, §3, the reduction stated immediately after Theorem 11, p. 19:5, and §3.3, Lemma 16, p. 19:8.
