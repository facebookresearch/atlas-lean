# Emptiness of weak nested data class memory automata is decidable and Ackermann-hard

There is an algorithm that decides, given a weak
[nested data class memory automaton](nested-data-class-memory-automaton.md) of any level $l$, whether it accepts some
data word. The problem is Ackermann-hard.

Weak means that every state is locally accepting, so that a run is accepting as soon as its last state is globally
accepting. Without this condition the problem is undecidable from level $2$ on:
[Emptiness of nested data class memory automata of level two is undecidable](emptiness-of-level-two-nested-class-memory-automata.md).

## Expansion

The steps have pages, linked below. For decidability: the configurations, as forests of bounded depth labelled by
states, with the order given by embedding of forests, form a well-structured transition system, and emptiness is a
coverability question. For hardness: the reduction from coverability in reset nets, and the hardness of that problem.
The one premise that is not proved is the hardness of coverability in reset nets under primitive recursive many-one
reductions. It gives the hardness of the question whether some data word is accepted, and of its complement, emptiness.
It remains to settle this premise, and to check both statements, and the reductions for which hardness is
meant, against Theorem 9 of the source.

## Depends on

- [Nested data class memory automaton](nested-data-class-memory-automaton.md)

## Proof depends on

- [Coverability is decidable for well-structured transition systems](../../../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/timed-and-infinite-state-verification/coverability-is-decidable-for-well-structured.md)
- [Weak nested data class memory automata are well-structured](../../../../../../ComputerScience/concurrent-systems-and-protocols/well-structured-transition-systems/weak-nested-class-memory-automata-are-well-structured.md), for decidability
- [Coverability in reset nets reduces to nonemptiness of weak nested class memory automata](../../../../../../ComputerScience/concurrent-systems-and-protocols/well-structured-transition-systems/reset-net-coverability-reduces-to-weak-nested-automata.md) and [Coverability in reset nets is Ackermann-hard](../../../../../../ComputerScience/concurrent-systems-and-protocols/well-structured-transition-systems/reset-net-coverability-is-ackermann-hard.md), for hardness

## Sources

- C. Cotton-Barratt, A. S. Murawski and C.-H. L. Ong, "Weak and Nested Class Memory Automata", in *Language and
  Automata Theory and Applications (LATA 2015)*, Lecture Notes in Computer Science 8977, pp. 188–199, 2015,
  doi:[10.1007/978-3-319-15579-1_14](https://doi.org/10.1007/978-3-319-15579-1_14), Theorem 9 (not read; unverified).
