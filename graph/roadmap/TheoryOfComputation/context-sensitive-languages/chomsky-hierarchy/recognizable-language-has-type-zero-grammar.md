# Every recursively enumerable language has a type-0 grammar

Let $\Sigma$ be a finite alphabet and $L\subseteq\Sigma^*$ a recursively enumerable language. There is an unrestricted grammar $G$ with terminal alphabet $\Sigma$, finitely many nonterminals and finitely many productions such that $L(G)=L$.

## Depends on

- [Turing-recognizable languages](turing-recognizable-languages.md)
- [Unrestricted grammar](../context-sensitive-grammars/csgrammar.md)
- [Language of an unrestricted grammar](../context-sensitive-grammars/language.md)

## Proof depends on

- [Acceptance of a word by a Turing machine](turing-machine-word-acceptance.md)
- [The reverse-computation grammar](reverse-computation-grammar.md)
- [Derivation in an unrestricted grammar](../context-sensitive-grammars/derives.md)

## Expansion

Proposition 7 starts with a machine recognizing $L$. Its grammar guesses an accepting configuration between two markers, works backwards toward the start configuration on $w$, then erases the markers, the start state and trailing blanks to leave $w$.

The notes call for induction on the computation length in one direction and on the derivation length in the other. The remaining obligation is the correspondence in both directions: every accepting computation must be represented, including steps at the tape boundary, and every terminal derivation must give an accepting computation, not just those in which the rules were applied in the intended order. The displayed productions and the induction claim on p. 4 are the sketch, not a separate proof of those obligations.

## Sources

- G. Agha and M. Viswanathan, *Theory of Computation*, Illinois CS 373, Fall 2010, [Lecture 19, §1.2, Proposition 7 and its final induction claim, p. 4](https://courses.grainger.illinois.edu/cs373/fa2010/lectures/notes19.pdf#page=4).
