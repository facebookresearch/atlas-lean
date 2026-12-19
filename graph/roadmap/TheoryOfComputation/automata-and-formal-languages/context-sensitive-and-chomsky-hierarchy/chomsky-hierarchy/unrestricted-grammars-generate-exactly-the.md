# Unrestricted grammars generate exactly the recursively enumerable languages

Let $\Sigma$ be a finite nonempty alphabet and $L \subseteq \Sigma^*$. There is an
[unrestricted (type-0) grammar](../context-sensitive-grammars/csgrammar.md) $G$ over
$\Sigma$ with [language](../context-sensitive-grammars/language.md) $L(G) = L$ if and only
if $L$ is [accepted by a Turing machine](turing-acceptance-by-halting.md), that is,
recursively enumerable.

Here $G$ has a finite set $V$ of nonterminals disjoint from $\Sigma$, a start symbol
$S \in V$ and finitely many productions $\alpha \to \beta$. Both $\alpha$ and $\beta$
range over $(\Sigma \cup V)^*$, so either may be empty. The language $L(G)$ consists
of the terminal words [derivable](../context-sensitive-grammars/derives.md) from $S$.

## Depends on

- [Unrestricted grammar](../context-sensitive-grammars/csgrammar.md)
- [Derivation in an unrestricted grammar](../context-sensitive-grammars/derives.md)
- [Language of an unrestricted grammar](../context-sensitive-grammars/language.md)
- [Turing acceptance by halting on the input word](turing-acceptance-by-halting.md)

## Proof depends on

- [Turing acceptance of an unrestricted grammar's language](acceptance-of-unrestricted-grammar-languages.md)
- [An unrestricted grammar for a Turing-acceptable language](grammar-for-a-turing-acceptable-language.md)

## Sources

- G. Agha and M. Viswanathan, *CS 373: Theory of Computation*, University of Illinois, Fall 2010, [lectures 2–3](https://courses.grainger.illinois.edu/cs373/fa2010/lectures/notes02-03.pdf), §2.1, Definitions 1, 3 and 4, p. 6 (alphabet, words and languages); [lecture 19](https://courses.grainger.illinois.edu/cs373/fa2010/lectures/notes19.pdf), §§1.1–1.2, Definitions 1 and 3, Theorem 5 and Propositions 6–7, pp. 2–4 (type-0 grammars and the two directions).
- C. Critchlow and D. Eck, [*Foundations of Computation*](https://math.hws.edu/FoundationsOfComputation/FoundationsOfComputation_2.3.2_6x9.pdf), 2nd ed., version 2.3.2, Hobart and William Smith Colleges, 2011, 6 × 9 edition, §4.6, pp. 219–220 (the left-side restriction in Definition 4.6 and the statement that it can be dropped), p. 224; §5.1, Definition 5.4, p. 234; §5.2, Theorem 5.2, p. 241.

- Theory of Computation lecture notes, University of Illinois CS 373, Fall 2010, lecture 19, Theorem 5, <https://courses.grainger.illinois.edu/cs373/fa2010/lectures/notes19.pdf>
- J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*, Addison-Wesley, 1979
- M. Sipser, *Introduction to the Theory of Computation*, 3rd ed., Cengage Learning, 2013
