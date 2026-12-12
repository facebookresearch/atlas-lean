# Acceptance by a nondeterministic two-tape machine

The first tape initially contains the input word and the second, the work tape, is blank. Both heads start at cell 1 of their respective tapes. At a step the machine reads the scanned symbols and chooses among the permitted changes of state, symbols and head positions. The word is accepted when **some** finite sequence of choices leads from the initial configuration to the accepting state. Other choices need not accept or halt.

## Depends on

- [Initial and accepting configurations of a Turing machine](turing-machine-word-acceptance.md)

## Proof depends on

None (acceptance convention).

## Sources

- G. Agha and M. Viswanathan, *Theory of Computation*, Illinois CS 373, Fall 2010, [Lecture 19, proof of Proposition 6, pp. 3–4](https://courses.grainger.illinois.edu/cs373/fa2010/lectures/notes19.pdf#page=3) (the two tapes and nondeterministic choices in the grammar search); [Lecture 14, §1.1, pp. 2–3](https://courses.grainger.illinois.edu/cs373/fa2010/lectures/notes14.pdf#page=2) (tapes and heads) and [§1.2, p. 8](https://courses.grainger.illinois.edu/cs373/fa2010/lectures/notes14.pdf#page=8) (acceptance by some sequence of choices).
