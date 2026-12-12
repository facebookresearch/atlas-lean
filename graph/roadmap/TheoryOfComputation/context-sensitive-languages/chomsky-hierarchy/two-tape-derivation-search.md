# Searching for an unrestricted grammar derivation on two tapes

Let $G$ be a type-0 grammar with finite terminal and nonterminal alphabets. There is a nondeterministic two-tape Turing machine that recognizes $L(G)$: an input word has an accepting run if and only if it is a terminal word derivable from the start symbol of $G$.

## Depends on

- [Acceptance by a nondeterministic two-tape machine](nondeterministic-two-tape-acceptance.md)
- [Unrestricted grammar](../context-sensitive-grammars/csgrammar.md)
- [Language of an unrestricted grammar](../context-sensitive-grammars/language.md)
- [Derivation in an unrestricted grammar](../context-sensitive-grammars/derives.md)

## Proof depends on

- [One rewriting step of a grammar](../context-sensitive-grammars/rewrites.md)

## Expansion

In the proof of Proposition 6, tape one holds the input. Tape two initially holds the start symbol. The machine guesses a production and a position at which its left side matches, then replaces that occurrence by the right side. When tape two consists of terminals, the notes compare it with tape one, accepting on equality and rejecting on inequality.

The outstanding proof obligation is completeness of the search for the stated grammar convention. The notes allow productions with a terminal-only left side, but the stated test rejects a branch at a mismatching terminal word. A proof must account for derivations that pass through such a word before reaching the input.

## Sources

- G. Agha and M. Viswanathan, *Theory of Computation*, Illinois CS 373, Fall 2010, [Lecture 19, Definitions 1 and 3 and the proof of Proposition 6, pp. 2–4](https://courses.grainger.illinois.edu/cs373/fa2010/lectures/notes19.pdf#page=3).
