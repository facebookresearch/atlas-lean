# Regular separability of disjoint context-free languages is undecidable

Given two context-free grammars $G_1,G_2$ over a common finite alphabet $\Sigma$, with the promise that their generated languages are disjoint, no algorithm decides whether a regular language $R\subseteq\Sigma^*$ contains $L(G_1)$ and is disjoint from $L(G_2)$. The problem is to find out whether a separator exists, not to test the promise.

## Proof idea

Kopczyński credits the undecidability result to Hunt and to Szymanski and Williams, and gives a reduction from the halting problem. The two context-free languages encode histories starting at the initial configuration of a Turing machine. One grammar checks transitions from odd-numbered configurations to the next configurations; the other checks the even-numbered transitions. Alternate configurations are written in reverse order.

If the computation does not halt, fix any proposed regular separator and let $\omega$ be its common idempotent exponent from Lemma 4.3. Take $k=\omega$. The two languages contain words with the same valid computation history and different unary suffixes, one $a^k$ and the other $a^{2k}$. These suffixes are syntactically equivalent for the separator, so it gives the same answer on both words. If the computation halts, the finite computation gives a regular separator. The two languages are therefore regularly separable exactly when the machine halts.

## Depends on

- [Context-free grammars and their generated languages](../../grammars-and-pushdown-automata/context-free-languages.md)
- [Regular separation of two word languages](regular-separation.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of the halting problem](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [A common idempotent exponent for syntactic equivalence](syntactic-exponent.md)

## Sources

- E. Kopczyński, “Invisible Pushdown Languages”, *LICS 2016*, pp. 867–872, [doi:10.1145/2933575.2933579](https://doi.org/10.1145/2933575.2933579), proof following Problem 2.2 and Lemma 4.3; [arXiv:1511.00289v1](https://arxiv.org/abs/1511.00289v1), Problem 2.2 and the computation-history construction. Kopczyński credits H. B. Hunt III, “On the Decidability of Grammar Problems” (1982), and T. G. Szymanski and J. H. Williams, “Non-canonical Extensions of Bottom-up Parsing Techniques” (1975).
