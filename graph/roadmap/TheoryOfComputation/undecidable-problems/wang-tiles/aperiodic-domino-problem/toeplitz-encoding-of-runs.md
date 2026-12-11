# Toeplitz coding of the state sequences of a machine

Let $S_M$ consist of the state sequences of nonterminating runs of a nondeterministic Turing machine $M$ on the empty input. Callard and Hellouin de Menibus encode these sequences in a one-dimensional subshift $T_M$. A configuration has a state layer and a binary Toeplitz layer. For some sequence $(s_t)\in S_M$, the state layer at every position of finite Toeplitz level $\ell$ is $s_\ell$. A position of infinite level may carry any state.

## Expansion

Separate the binary Toeplitz subshift and its levels (Definition 12), the coding rule (Definition 13), and the effectivity of $T_M$ (Lemma 14).

## Depends on

- [The machine and empty-input runs in State Recurrence](state-recurrence.md)
- [Subshifts of finite type, sofic and effective subshifts](subshifts-and-the-aperiodic-domino-problem.md)

## Proof depends on

None.

## Sources

- Antonin Callard and Benjamin Hellouin de Menibus, [*The Aperiodic Domino Problem in Higher Dimension*](https://doi.org/10.4230/LIPIcs.STACS.2022.19), STACS 2022, §3.1, Definitions 12–13 and Lemma 14, pp. 19:5–19:6.
