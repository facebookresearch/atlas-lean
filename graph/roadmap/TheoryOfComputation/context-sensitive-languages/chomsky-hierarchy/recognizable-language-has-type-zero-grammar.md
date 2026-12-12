# Every recursively enumerable language has a type-0 grammar

Let $\Sigma$ be a finite alphabet and $L\subseteq\Sigma^*$ a recursively enumerable language. There is an unrestricted grammar $G$ with terminal alphabet $\Sigma$, finitely many nonterminals and finitely many productions such that $L(G)=L$.

## Depends on

- [Turing-recognizable languages](turing-recognizable-languages.md)
- [Unrestricted grammar](../context-sensitive-grammars/csgrammar.md)
- [Language of an unrestricted grammar](../context-sensitive-grammars/language.md)

## Proof depends on

- [Acceptance of a word by a Turing machine](turing-machine-word-acceptance.md)
- [One rewriting step of a grammar](../context-sensitive-grammars/rewrites.md)
- [Derivation in an unrestricted grammar](../context-sensitive-grammars/derives.md)

## Expansion

Proposition 7 sketches a grammar that guesses an accepting configuration between two markers, reverses machine steps, and erases the markers, the start state and trailing blanks. Its displayed reverse rule for a left move uses the tape symbol to the left of the head. It does not cover the first cell, where a left move leaves the head in place.

A proof still needs a grammar whose terminal derivations correspond to accepting computations in both directions. The induction claim at the end of the sketch does not supply the missing boundary case.

## Sources

- G. Agha and M. Viswanathan, *Theory of Computation*, Illinois CS 373, Fall 2010, [Lecture 19, §1.2, Proposition 7 and its final induction claim, p. 4](https://courses.grainger.illinois.edu/cs373/fa2010/lectures/notes19.pdf#page=4); [Lecture 13, Definition 1, pp. 5–6](https://courses.grainger.illinois.edu/cs373/fa2010/lectures/notes13.pdf#page=6) (left moves at the first cell).
