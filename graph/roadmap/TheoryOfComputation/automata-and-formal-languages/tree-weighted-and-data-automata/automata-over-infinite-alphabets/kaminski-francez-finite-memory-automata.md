# Kaminski–Francez theorem on finite-memory automata

Languages of finite-memory automata over an infinite alphabet are closed under union, intersection, concatenation and Kleene star but not under complement, and their emptiness problem is decidable.

**Theorem (Kaminski and Francez, 1994).** Let $D$ be an infinite alphabet. A *finite-memory automaton* with $k$ registers has finitely many states, an initial assignment of distinct elements of $D$ (or empty) to its registers, and transitions that on reading $d \in D$ either compare $d$ with the content of a register or, if $d$ is stored in no register, store $d$ in a register, overwriting its content; it accepts a word over $D$ if some run ends in a final state. The class of languages accepted by finite-memory automata is closed under union, intersection, concatenation and Kleene star, is not closed under complementation, and it is decidable whether a given finite-memory automaton accepts some word.

## Expansion

Closure under union, concatenation and star uses the usual constructions with register renaming; intersection uses a product automaton whose registers are the union of the registers, with consistency of equalities enforced. Emptiness is decidable because a run only depends on the equality pattern of the input with the current register contents, so a finite abstraction (states together with the equality type of register contents) captures reachability; it suffices to consider inputs over a finite subset of $D$ of size $k + 1$. Non-closure under complement: the language of words in which some letter occurs twice is accepted with one register, but its complement (all letters distinct) is not, by a pigeonhole argument on register contents.

Key unstated prerequisites needed before this node is ready for formalization:

- Register automata over infinite alphabets and their configurations
- Finite abstractions by equality types of register contents
- Pigeonhole arguments on bounded memory

## Depends on

- [Dra Recognizable iff nra and co Nra](../register-automata-on-data-words/part-02/part-08/dra-recognizable-iff-nra-and-co-nra.md)
- [Kleene's theorem](../../regular-languages-and-finite-automata/kleene-s-theorem/is-regular-iff-exists-regex.md)

## Proof depends on

- [Dra Recognizable iff nra and co Nra](../register-automata-on-data-words/part-02/part-08/dra-recognizable-iff-nra-and-co-nra.md)
- [Kleene's theorem](../../regular-languages-and-finite-automata/kleene-s-theorem/is-regular-iff-exists-regex.md)

## Sources

- M. Kaminski and N. Francez, "Finite-memory automata", *Theoretical Computer Science* 134 (1994), 329–363, [https://doi.org/10.1016/0304-3975(94)90242-9](https://doi.org/10.1016/0304-3975(94)90242-9) (closure and decidability properties).
