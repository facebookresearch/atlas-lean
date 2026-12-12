# Emptiness of weak nested data class memory automata is Ackermann-hard

Under standard finite encodings, deciding whether the language of a weak
[nested data class memory automaton](nested-data-class-memory-automata.md) is empty is Ackermann-hard: no decision
algorithm has a primitive-recursive worst-case running-time bound.

## Depends on

- [Nested data class memory automata](nested-data-class-memory-automata.md)

## Proof depends on

- [Coverability of reset Petri nets is Ackermann-hard](coverability-of-reset-petri-nets-is-ackermann-hard.md)
- [Reset-net coverability reduces to weak nested data class memory automaton emptiness](reset-net-coverability-reduces-to-weak-ndcma-emptiness.md)

## Expansion

Theorem 9 states this lower bound and points to Example 8's reset-net-coverability encoding. The checked source gives
the qualitative reduction but no bound on its running time or output size. To justify the hardness transfer under the
definition above, a complete expansion must give or cite a primitive-recursive bound on that construction. Until then
this page remains not ready.

## Sources

- C. Cotton-Barratt, A. S. Murawski and C.-H. L. Ong, "Weak and Nested Class Memory Automata", in *Language and Automata Theory and Applications (LATA 2015)*, Lecture Notes in Computer Science 8977, pp. 188–199, 2015, doi:[10.1007/978-3-319-15579-1_14](https://doi.org/10.1007/978-3-319-15579-1_14), Example 8 and Theorem 9. The theorem asserts Ackermann-hardness, but the source does not state a complexity bound for the encoding.
- Philippe Schnoebelen, "Revisiting Ackermann-Hardness for Lossy Counter Machines and Reset Petri Nets", in *Mathematical Foundations of Computer Science 2010*, Lecture Notes in Computer Science 6281, pp. 616–628, 2010, doi:[10.1007/978-3-642-15155-2_54](https://doi.org/10.1007/978-3-642-15155-2_54), introduction and Section 6 (the reset-net coverability lower bound used as the source problem).
