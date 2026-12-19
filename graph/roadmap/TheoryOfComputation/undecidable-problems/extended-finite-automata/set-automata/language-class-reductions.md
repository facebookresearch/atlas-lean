# Proof reductions for regularity and deterministic realizability

Regularity asks for a finite automaton with the same language as a given nondeterministic set automaton; deterministic realizability asks for a deterministic **set** automaton instead. In neither question is the comparison automaton part of the input.

For each class, identify the source decision problem and the effective transformation used by Kutrib, Malcher and Wendlandt. Specify which source instances produce a language in the class and which produce one outside it, and justify both directions. The two target classes must be treated separately.

## Depends on

- [Set automata](set-automata.md)
- [Language accepted from a DFA state](../../../regular-languages/automata-and-expressions/kleene-s-theorem/from-state.md)
- [Languages accepted by deterministic set automata](deterministic-set-languages.md)

## Proof depends on

- [Recognizing invalid computations with a set automaton](recognizing-invalid-computations.md)

## Sources

- M. Kutrib, A. Malcher and M. Wendlandt, [“Set automata”](https://doi.org/10.1142/S0129054116400062), *International Journal of Foundations of Computer Science* 27(2) (2016), 187–214.
- A. A. Rubtsov and M. N. Vyalyi, “On computational complexity of set automata”, *Information and Computation* 281 (2021), 104797; [arXiv:1704.03730v2, §1.1, Theorem 3](https://arxiv.org/pdf/1704.03730v2#page=3), restating Kutrib, Malcher and Wendlandt.
- A. A. Rubtsov and M. N. Vyalyi, “On computational complexity of set automata”, *Information and Computation* 281 (2021), 104797; [arXiv:1704.03730v2, §1.1, p. 3](https://arxiv.org/pdf/1704.03730v2#page=3), the sentence immediately before Theorem 3.
