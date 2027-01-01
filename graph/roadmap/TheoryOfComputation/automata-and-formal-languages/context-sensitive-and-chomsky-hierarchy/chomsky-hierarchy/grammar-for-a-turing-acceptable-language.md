# An unrestricted grammar for a Turing-acceptable language

Let $\Sigma$ be a finite nonempty alphabet and let $L \subseteq \Sigma^*$ be
[Turing-acceptable](turing-acceptance-by-halting.md). Then some
[unrestricted grammar](../context-sensitive-grammars/csgrammar.md) $G$ with terminal
alphabet $\Sigma$, finitely many nonterminals and finitely many productions has
[language](../context-sensitive-grammars/language.md) $L(G) = L$.

## Depends on

- [Turing acceptance by halting on the input word](turing-acceptance-by-halting.md)
- [Unrestricted grammar](../context-sensitive-grammars/csgrammar.md)
- [Language of an unrestricted grammar](../context-sensitive-grammars/language.md)

## Proof depends on

- [One rewriting step of a grammar](../context-sensitive-grammars/rewrites.md)
- [Derivation in an unrestricted grammar](../context-sensitive-grammars/derives.md)

## Expansion

Critchlow and Eck (§5.2, pp. 239–241) start their simulation with a machine computing
a function whose range is $L$. For this route, source the range representation for
nonempty $L$ and handle the empty language separately. Split the simulation into
lemmas about encoding configurations, simulating transitions and recovering exactly
the terminal outputs.

## Sources

- C. Critchlow and D. Eck, [*Foundations of Computation*](https://math.hws.edu/FoundationsOfComputation/FoundationsOfComputation_2.3.2_6x9.pdf), 2nd ed., version 2.3.2, Hobart and William Smith Colleges, 2011, 6 × 9 edition, §3.1, p. 139; §4.6, pp. 219–220, Definition 4.6; §5.1, Definition 5.4, p. 234; §5.2, pp. 239–241, Theorem 5.2.
- G. Agha and M. Viswanathan, *CS 373: Theory of Computation*, University of Illinois, Fall 2010, [lecture 19](https://courses.grainger.illinois.edu/cs373/fa2010/lectures/notes19.pdf), §§1.1–1.2, Definitions 1 and 3 and Proposition 7, pp. 2–4 (generation from recursive enumerability).
