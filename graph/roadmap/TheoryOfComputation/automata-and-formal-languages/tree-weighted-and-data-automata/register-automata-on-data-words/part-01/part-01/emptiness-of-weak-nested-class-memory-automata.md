# Emptiness of weak nested data class memory automata is decidable and Ackermann-hard

There is an algorithm that decides, given a weak
[nested data class memory automaton](nested-data-class-memory-automaton.md) of any level $l$, whether it accepts some
data word. The problem is Ackermann-hard.

Weak means that every state is locally accepting, so that a run is accepting as soon as its last state is globally
accepting. Without this condition the problem is undecidable from level $2$ on:
[Emptiness of nested data class memory automata of level two is undecidable](emptiness-of-level-two-nested-class-memory-automata.md).

## Expansion

- Check both statements, and the reductions for which hardness is meant, against Theorem 9 of the source.
- For decidability: the configurations, as forests of bounded depth labelled by states, with the order given by
  embedding of forests, form a well-structured transition system, and emptiness is a coverability question.
- For hardness: the reduction from coverability in reset nets, and the hardness of that problem, each on its page.

## Depends on

- [Nested data class memory automaton](nested-data-class-memory-automaton.md)

## Proof depends on

- [Coverability is decidable for well-structured transition systems](../../../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/timed-and-infinite-state-verification/coverability-is-decidable-for-well-structured.md)

## Sources

- C. Cotton-Barratt, A. S. Murawski and C.-H. L. Ong, "Weak and Nested Class Memory Automata", in *Language and
  Automata Theory and Applications (LATA 2015)*, Lecture Notes in Computer Science 8977, pp. 188–199, 2015,
  doi:[10.1007/978-3-319-15579-1_14](https://doi.org/10.1007/978-3-319-15579-1_14), Theorem 9 (not read; unverified).
