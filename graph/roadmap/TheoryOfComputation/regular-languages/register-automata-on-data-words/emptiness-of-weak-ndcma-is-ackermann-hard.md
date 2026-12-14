# Emptiness of weak nested data class memory automata is Ackermann-hard

Theorem 9 of the source states that deciding whether the language of a weak
[nested data class memory automaton](nested-data-class-memory-automata.md) is empty is Ackermann-hard. In the
complexity convention inherited from the reset-net lower bound, this excludes a primitive-recursive running-time
bound.

## Depends on

- [Nested data class memory automata](nested-data-class-memory-automata.md)
- [A multi-tape machine deciding a language](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/decides.md)
- [Deterministic time classes on multi-tape machines](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/dtime.md)

## Proof depends on

- [Coverability of reset Petri nets is Ackermann-hard](coverability-of-reset-petri-nets-is-ackermann-hard.md)
- [Reset-net coverability reduces to weak nested data class memory automaton emptiness](reset-net-coverability-reduces-to-weak-ndcma-emptiness.md)

## Expansion

A ready formal statement must fix Boolean-string codings and input-length measures for both reset-net coverability
instances and weak-NDCMA emptiness instances. It must state the lower bound using multi-tape deciders and
$\mathrm{DTIME}$, supported by a planned prerequisite that connects primitive-recursive functions such as
`Nat.Primrec` to admissible time bounds. Theorem 9 and Example 8 give the qualitative reduction, but the checked source
gives no primitive-recursive bound on the construction's running time or output size. A complete dependency chain
therefore also needs a formally bounded encoding and a complexity-preservation theorem transferring the reset-net
lower bound. Until those coding, `Nat.Primrec`, and reduction-bound prerequisites exist, this page is not a ready
formalization task.

## Sources

- Conrad Cotton-Barratt, Andrzej S. Murawski and C.-H. Luke Ong, "Weak and Nested Class Memory Automata", in *Language and Automata Theory and Applications (LATA 2015)*, Lecture Notes in Computer Science 8977, pp. 188–199, 2015, doi:[10.1007/978-3-319-15579-1_14](https://doi.org/10.1007/978-3-319-15579-1_14), Example 8 and Theorem 9. The theorem asserts Ackermann-hardness, but the source does not state a complexity bound for the encoding.
- Philippe Schnoebelen, "Revisiting Ackermann-Hardness for Lossy Counter Machines and Reset Petri Nets", in *Mathematical Foundations of Computer Science 2010*, Lecture Notes in Computer Science 6281, pp. 616–628, 2010, doi:[10.1007/978-3-642-15155-2_54](https://doi.org/10.1007/978-3-642-15155-2_54), introduction and Section 6. Theorem 6.2 treats extended reset machines; the paragraph after it defers the conversion to reset machines proper to the full version while retaining the paper's reset-net hardness conclusion.
