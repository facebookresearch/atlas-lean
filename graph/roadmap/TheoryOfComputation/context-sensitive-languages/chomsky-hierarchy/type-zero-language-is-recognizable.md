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
- [One rewriting step of a grammar](../context-sensitive-grammars/rewrites.md)

## Expansion

Proposition 6 sketches a search: keep the input on one tape and guess successive grammar rewrites on the other, starting from the start symbol. The sketch compares a terminal word with the input and rejects on a mismatch. Under the unrestricted production convention, a terminal word can itself be rewritten. The sketch therefore does not establish that the search accepts every derivable input.

A proof still needs a recognizer that accepts exactly the derivable terminal words. If it uses a nondeterministic two-tape machine, it must also justify recognition in the ordinary one-tape model.

## Sources

- G. Agha and M. Viswanathan, *Theory of Computation*, Illinois CS 373, Fall 2010, [Lecture 19, §1.2, Proposition 6, pp. 3–4](https://courses.grainger.illinois.edu/cs373/fa2010/lectures/notes19.pdf#page=3).
