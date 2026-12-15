# Whether a context-free language is a chain, or has exponential antichain growth, is undecidable

For context-free grammars over a partially ordered alphabet it is undecidable whether all generated words are pairwise comparable in the lexicographic order, and also whether the language has exponential antichain growth.

**Theorem.** Order words [lexicographically](antichain-growth-of-a-language.md) by a partial order on their alphabet. There is no algorithm that decides, given a finite partially ordered alphabet $\Sigma$ and a context-free grammar $G$ over $\Sigma$, whether $L(G)$ is a chain (the problem CFG-Chain). There is no algorithm that decides, given such $\Sigma$ and $G$, whether $L(G)$ has exponential antichain growth (the problem CFG-ExpAntichain).

For [regular languages](../../regular-languages-and-finite-automata/kleene-s-theorem/is-regular-iff-exists-regex.md), given by NFAs, exponential antichain growth is decidable in [polynomial time](../../../complexity-classes/the-classes-p-np-and-conp/p.md) (Theorem 18 of the source). Every context-free language has either polynomial or exponential antichain growth (Theorem 34), so the second problem is also that of deciding which of the two cases holds.

## Depends on

- [Antichain growth of a language](antichain-growth-of-a-language.md)
- [Partially ordered set](../../../../Order/ordered-sets/partial-order.md)
- [Context-free languages](../../context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Whether two context-free languages intersect is undecidable](../../../undecidable-problems/undecidable-problems-for-context-free-grammars/exists-not-tm2-decidable-overlap.md)
- [PCP many-one reduces to nonemptiness of the intersection of two context-free languages](../../../undecidable-problems/intersection-problem-for-context-free-languages/many-one-reducible-pcp-inter.md)
- [A polynomial-time chain construction for two context-free grammars](chain-construction-for-two-context-free-grammars.md)
- [The Kleene star of a prefix-free chain is a chain](kleene-star-of-a-prefix-free-chain.md)
- [A polynomial-time antichain-growth construction for a context-free grammar](antichain-growth-construction-for-a-context-free-grammar.md)

## Sources

- D. Mestel, "Widths of Regular and Context-Free Languages", in *39th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2019)*, Leibniz International Proceedings in Informatics 150, Schloss Dagstuhl–Leibniz-Zentrum für Informatik, 2019, article 49, doi:[10.4230/LIPIcs.FSTTCS.2019.49](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.49); read as arXiv:1709.08696v5, whose numbering is used here: Definition 35, Lemmas 36 to 39, Theorem 40, Theorem 18 and Theorem 34.
