# Emptiness of nested data class memory automata of level two is undecidable

No algorithm decides, given a
[nested data class memory automaton](nested-data-class-memory-automaton.md) $\mathcal{A}$ over a nested data set of
level $2$, whether $\mathcal{A}$ accepts some data word. This holds already for automata over an alphabet with one
letter.

What changes if every state is locally accepting? Compare the [emptiness problem for the weak model](emptiness-of-weak-nested-class-memory-automata.md).

## Expansion

A good expansion adds a page for the automaton that simulates a two-counter machine, with the invariant that relates
the counters to the numbers of data values with a given memory.

## Depends on

- [Nested data class memory automaton](nested-data-class-memory-automaton.md)
- [Decidability by multi-stack machines](../../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md), for the
  undecidability of the halting problem of two-counter machines started with zero counters

## Sources

- The result is derived here by a reduction from two-counter machines. C. Cotton-Barratt, A. S. Murawski and
  C.-H. L. Ong, "Weak and Nested Class Memory Automata", in *Language and Automata Theory and Applications (LATA
  2015)*, Lecture Notes in Computer Science 8977, pp. 188–199, 2015,
  doi:[10.1007/978-3-319-15579-1_14](https://doi.org/10.1007/978-3-319-15579-1_14), Theorem 9, state it for nested data
  class memory automata (not read; unverified).
