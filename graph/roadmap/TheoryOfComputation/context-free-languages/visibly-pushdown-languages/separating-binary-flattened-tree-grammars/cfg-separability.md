# Regular separability of disjoint context-free languages is undecidable

Given two context-free grammars $G_1,G_2$ over a common finite alphabet $\Sigma$, with the promise that their generated languages are disjoint, no algorithm decides whether a regular language $R\subseteq\Sigma^*$ contains $L(G_1)$ and is disjoint from $L(G_2)$. The problem is to find out whether a separator exists, not to test the promise.

## Proof idea

Kopczyński credits the undecidability result to Hunt and to Szymanski and Williams, and sketches a reduction from the halting problem. The two context-free languages encode histories starting at the initial configuration of a Turing machine. One grammar checks transitions from odd-numbered configurations to the next configurations; the other checks the even-numbered transitions. Alternate configurations are written in reverse order. With the two different unary suffix lengths in the construction, the resulting languages are separable exactly when the machine halts.

## Depends on

- [Context-free grammars and their generated languages](../../grammars-and-pushdown-automata/context-free-languages.md)
- [Regular separation of two word languages](regular-separation.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of the halting problem](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)

## Sources

- E. Kopczyński, “Invisible Pushdown Languages”, *LICS 2016*, pp. 867–872, [doi:10.1145/2933575.2933579](https://doi.org/10.1145/2933575.2933579); [arXiv:1511.00289v1](https://arxiv.org/abs/1511.00289v1), Problem 2.2 and the halting reduction immediately following it. Kopczyński credits H. B. Hunt III, “On the Decidability of Grammar Problems” (1982), and T. G. Szymanski and J. H. Williams, “Non-canonical Extensions of Bottom-up Parsing Techniques” (1975).
