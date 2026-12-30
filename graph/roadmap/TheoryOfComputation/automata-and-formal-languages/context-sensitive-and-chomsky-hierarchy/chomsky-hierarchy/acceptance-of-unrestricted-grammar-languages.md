# Turing acceptance of an unrestricted grammar's language

Let $G$ be an [unrestricted grammar](../context-sensitive-grammars/csgrammar.md)
with a finite nonempty terminal alphabet $\Sigma$, finitely many nonterminals and
finitely many productions. Either side of a production may be any word over the two
alphabets, including the empty word. Then the [language](../context-sensitive-grammars/language.md)
$L(G) \subseteq \Sigma^*$ is [Turing-acceptable](turing-acceptance-by-halting.md).

## Depends on

- [Unrestricted grammar](../context-sensitive-grammars/csgrammar.md)
- [Language of an unrestricted grammar](../context-sensitive-grammars/language.md)
- [Turing acceptance by halting on the input word](turing-acceptance-by-halting.md)

## Proof depends on

- [One rewriting step of a grammar](../context-sensitive-grammars/rewrites.md)
- [Derivation in an unrestricted grammar](../context-sensitive-grammars/derives.md)

## Expansion

Separate the machine that searches derivations from the proof that it finds exactly
$L(G)$. Critchlow and Eck (§5.2, pp. 238–239) describe the search for grammars whose
left sides contain a nonterminal (§4.6, Definition 4.6). The search details for empty
left sides and for continuing past a terminal word still need a source.

## Sources

- G. Agha and M. Viswanathan, *CS 373: Theory of Computation*, University of Illinois, Fall 2010, [lecture 19](https://courses.grainger.illinois.edu/cs373/fa2010/lectures/notes19.pdf), §§1.1–1.2, Definitions 1 and 3 and Proposition 6, pp. 2–4 (unrestricted productions and recursive enumerability).
- C. Critchlow and D. Eck, [*Foundations of Computation*](https://math.hws.edu/FoundationsOfComputation/FoundationsOfComputation_2.3.2_6x9.pdf), 2nd ed., version 2.3.2, Hobart and William Smith Colleges, 2011, 6 × 9 edition, §3.1, p. 139; §4.6, pp. 219–220 (removing the left-side restriction and Definition 4.6); §5.1, Definition 5.4, p. 234; §5.2, pp. 238–239 and Theorem 5.2, p. 241.
