# Exponential antichain growth is undecidable for context-free grammars

There is no algorithm that, given a finite partially ordered alphabet $\Sigma$ and a context-free grammar $G$ over $\Sigma$, decides whether $L(G)$ has exponential antichain growth in the induced lexicographic order. This decision problem is called **CFG-ExpAntichain**.

The property being tested is the existence of an exponential language $A\subseteq L(G)$ such that, for each $n$, the distinct words of $A$ of length $n$ are pairwise incomparable. It does not require words of different lengths in $A$ to be incomparable.

The marked-star lemma takes a grammar with accessible, productive nonterminals. The trimming theorem requires a nonempty language; grammar emptiness is a separate, decidable test.

## Depends on

- [Context-free languages](../grammars-and-pushdown-automata/context-free-languages.md)
- [Antichain growth of a language](antichain-growth-of-a-language.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [It is undecidable whether a context-free grammar generates a chain](undecidability-of-the-context-free-chain-problem.md)
- [A marked grammar star has exponential antichain growth exactly when the original language is not a chain](antichain-growth-of-a-marked-grammar-star.md)
- [Decidability by multi-stack machines is closed under complement](../../computability/decidable-and-recognizable-predicates/not.md)
- [Decidability transfers along mapping reductions](../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Emptiness of context-free grammars is decidable](../../decision-procedures/emptiness-of-context-free-grammars/tm2-decidable-language-eq-zero.md)
- [Eliminating useless symbols from a grammar with nonempty language](eliminating-useless-symbols-from-a-nonempty-grammar.md)
- [Sentential forms of productive nonterminals derive terminal words](../../decision-procedures/emptiness-of-context-free-grammars/exists-derives-of-forall.md)
- [Concatenating derivations](../grammars-and-pushdown-automata/context-free-grammars/derives-append.md)

## Sources

- David Mestel, [“Widths of Regular and Context-Free Languages”](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.49), FSTTCS 2019, LIPIcs 150, article 49, §2, Definitions 7–9, p. 49:3; §5, Definition 35, Lemma 39 and Theorem 40 (CFG-ExpAntichain), pp. 49:10–49:11.
- J. E. Hopcroft, R. Motwani and J. D. Ullman, [*Introduction to Automata Theory, Languages, and Computation*](https://www.informit.com/store/introduction-to-automata-theory-languages-and-computation-9780321462251), 3rd ed., §7.1, Theorems 7.2, 7.4 and 7.6.
- M. Sipser, *Introduction to the Theory of Computation*, 3rd ed., Theorem 4.8 (decidability of grammar emptiness).
