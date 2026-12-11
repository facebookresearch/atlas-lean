# It is undecidable whether a context-free grammar generates a chain

There is no algorithm that, given a finite partially ordered alphabet $\Sigma$ and a context-free grammar $G$ over $\Sigma$, decides whether every two words in $L(G)$ are comparable in the induced lexicographic order. This decision problem is called **CFG-Chain**.

## Depends on

- [Context-free languages](../grammars-and-pushdown-automata/context-free-languages.md)
- [Antichain growth of a language](antichain-growth-of-a-language.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Overlap of binary context-free grammars is undecidable](../../undecidable-problems/undecidability-of-overlap-and-ambiguity-for-bina/not-tm2-decidable-overlap-bool.md)
- [A tagged union of grammar languages is a chain exactly when they are disjoint](chain-test-for-tagged-grammar-union.md)
- [Decidability by multi-stack machines is closed under complement](../../computability/decidable-and-recognizable-predicates/not.md)
- [Decidability transfers along mapping reductions](../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- David Mestel, [“Widths of Regular and Context-Free Languages”](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.49), FSTTCS 2019, LIPIcs 150, article 49, §5, Definition 35, Lemmas 36–37 and Theorem 40 (CFG-Chain), pp. 49:10–49:11.
