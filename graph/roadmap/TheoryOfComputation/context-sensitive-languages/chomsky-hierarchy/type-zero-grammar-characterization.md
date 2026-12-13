# Type-0 grammars characterize the recursively enumerable languages

Let $\Sigma$ be a finite alphabet and $L\subseteq\Sigma^*$ a language. Then $L$ is accepted by a Turing machine (equivalently, is recursively enumerable) if and only if there is a type-0 grammar $G$ with terminal alphabet $\Sigma$ such that $L=L(G)$.

Here $G$ has a finite nonterminal alphabet $V$, a start symbol $S\in V$, and finitely many productions $\alpha\to\beta$ with $\alpha,\beta\in(\Sigma\cup V)^*$. Neither side is required to be nonempty or to contain a nonterminal. The language $L(G)$ consists of the terminal words derivable from $S$ in finitely many steps.

## Depends on

- [Unrestricted grammar](../context-sensitive-grammars/csgrammar.md)
- [Derivation in an unrestricted grammar](../context-sensitive-grammars/derives.md)
- [Language of an unrestricted grammar](../context-sensitive-grammars/language.md)
- [Acceptance of a word by a Turing machine](turing-machine-word-acceptance.md)
- [Turing-recognizable languages](turing-recognizable-languages.md)

## Proof depends on

- [The language of a type-0 grammar is recursively enumerable](type-zero-language-is-recognizable.md)
- [Every recursively enumerable language has a type-0 grammar](recognizable-language-has-type-zero-grammar.md)

## Sources

- G. Agha and M. Viswanathan, *Theory of Computation*, Illinois CS 373, Fall 2010, [Lecture 19, Definitions 1 and 3, Theorem 5 and Propositions 6–7, pp. 2–4](https://courses.grainger.illinois.edu/cs373/fa2010/lectures/notes19.pdf#page=3).
- J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*, Addison-Wesley, 1979.
- M. Sipser, *Introduction to the Theory of Computation*, 3rd ed., Cengage Learning, 2013.
