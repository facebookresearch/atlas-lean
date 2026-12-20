# Aperiodicity detects the recurring state of the encoded run

Let $M$ be a nondeterministic Turing machine, let $q_0$ be one of its states, and let $Y_3$ be the three-dimensional sofic subshift constructed for $(M,q_0)$. A configuration $y\in Y_3$ has no nonzero period if and only if $q_0$ occurs infinitely often in the state sequence it encodes, which comes from a run of $M$ on the empty input.

## Depends on

- [State Recurrence on the empty input](state-recurrence.md)
- [The construction of the subshift and its state and arrow layers](sofic-recurrence-construction.md)
- [Strongly aperiodic configurations](subshifts-and-the-aperiodic-domino-problem.md)

## Proof depends on

- [The periods broken by slices in the three-dimensional construction](sofic-recurrence-construction.md)

## Sources

- Antonin Callard and Benjamin Hellouin de Menibus, [*The Aperiodic Domino Problem in Higher Dimension*](https://doi.org/10.4230/LIPIcs.STACS.2022.19), STACS 2022, §3.3, Lemma 16 and its proof using Claim 15, p. 19:8.
