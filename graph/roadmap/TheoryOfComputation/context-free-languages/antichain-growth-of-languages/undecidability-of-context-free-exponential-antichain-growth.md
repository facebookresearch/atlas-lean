# Exponential antichain growth is undecidable for context-free grammars

There is no algorithm that, given a finite partially ordered alphabet $\Sigma$ and a context-free grammar $G$ over $\Sigma$, decides whether $L(G)$ has exponential antichain growth in the induced lexicographic order. This decision problem is called **CFG-ExpAntichain**.

The property being tested is the existence of an exponential language $A\subseteq L(G)$ such that, for each $n$, the distinct words of $A$ of length $n$ are pairwise incomparable. It does not require words of different lengths in $A$ to be incomparable.

## Depends on

- [Context-free languages](../grammars-and-pushdown-automata/context-free-languages.md)
- [Antichain growth of a language](antichain-growth-of-a-language.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [It is undecidable whether a context-free grammar generates a chain](undecidability-of-the-context-free-chain-problem.md)
- [A marked grammar star has exponential antichain growth exactly when the original language is not a chain](antichain-growth-of-a-marked-grammar-star.md)

## Sources

- David Mestel, [“Widths of Regular and Context-Free Languages”](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.49), FSTTCS 2019, LIPIcs 150, article 49, §2, Definitions 7–9, p. 49:3; §5, Definition 35, Lemma 39 and Theorem 40 (CFG-ExpAntichain), pp. 49:10–49:11.
