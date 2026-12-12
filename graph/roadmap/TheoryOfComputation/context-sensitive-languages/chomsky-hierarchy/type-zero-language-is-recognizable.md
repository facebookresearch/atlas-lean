# The language of a type-0 grammar is recursively enumerable

Let $G$ be an unrestricted grammar with finite nonterminal alphabet $V$, finite terminal alphabet $\Sigma$, start symbol $S\in V$, and finitely many productions between words over $\Sigma\cup V$. Then $L(G)$, the set of terminal words derivable from $S$, is recursively enumerable.

## Depends on

- [Unrestricted grammar](../context-sensitive-grammars/csgrammar.md)
- [Language of an unrestricted grammar](../context-sensitive-grammars/language.md)
- [Derivation in an unrestricted grammar](../context-sensitive-grammars/derives.md)
- [Turing-recognizable languages](turing-recognizable-languages.md)

## Proof depends on

- [Acceptance by a nondeterministic two-tape machine](nondeterministic-two-tape-acceptance.md)
- [Acceptance of a word by a one-tape Turing machine](turing-machine-word-acceptance.md)
- [Searching for an unrestricted grammar derivation on two tapes](two-tape-derivation-search.md)

## Expansion

Proposition 6 uses a nondeterministic machine with two tapes. To conclude recognizability in the [ordinary one-tape model](turing-machine-word-acceptance.md), the simulation must preserve the existence of an accepting run on each input. Lecture 19 gives the grammar search but does not give this change of machine model.

## Sources

- G. Agha and M. Viswanathan, *Theory of Computation*, Illinois CS 373, Fall 2010, [Lecture 19, §1.2, Proposition 6, pp. 3–4](https://courses.grainger.illinois.edu/cs373/fa2010/lectures/notes19.pdf#page=3).
