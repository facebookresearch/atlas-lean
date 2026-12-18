# Semilinear letter counts for reversal-bounded multi-head automata

For an input alphabet $A=\{a_1,\ldots,a_m\}$ listed without repetition, call a
language letter-bounded if it is contained in $a_1^* \cdots a_m^*$ in that order.
A head reversal is a change between leftward and rightward motion, ignoring
stationary moves. The reversal bound is a constant independent of the input
word and the run.

Let $k \ge 1$ be an integer. Suppose a two-way nondeterministic $k$-head finite
automaton with a constant bound on head reversals accepts a letter-bounded
language $L$ over $A$. Its Parikh image

$$
\{ (|w|_{a_1},\ldots,|w|_{a_m}) : w \in L \}
$$

is semilinear, that is, a finite union of linear sets. Here $|w|_a$ counts the
occurrences of $a$ in $w$.

## Depends on

- [Multi-head finite automata](multi-head-finite-automata.md)
- [Letter Block Language](../letter-block-language.md)
- [Parikh image of a language](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/parikh-image.md)
- [Semilinear set of vectors](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md)

## Proof depends on

None.

## Sources

- M. Holzer, M. Kutrib and A. Malcher, [*Multi-Head Finite Automata: Characterizations, Concepts and Open Problems*](https://arxiv.org/pdf/0906.3051v1), EPTCS 1 (2009), 93–107, §4.1, Definition 18 and the Parikh map on p. 99, Lemma 19 on p. 100.
