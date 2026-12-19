# A polynomial-time antichain-growth construction for a context-free grammar

Let $G$ be a [context-free grammar](../../context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md) over a finite [partially ordered alphabet](../../../../Order/ordered-sets/partial-order.md) $\Sigma$. Extend $\Sigma$ by a new letter $0$, retaining its order and placing every letter of $\Sigma$ below $0$.

A context-free grammar $\widetilde{G}$ over $\widetilde{\Sigma}=\Sigma\cup\{0\}$ satisfying

$$
L(\widetilde{G})=(L(G)0)^*
$$

can be constructed in [polynomial time](../../../complexity-classes/the-classes-p-np-and-conp/p.md). With the induced [lexicographic orders and antichain growth](antichain-growth-of-a-language.md),

$$
L(\widetilde{G})\text{ has exponential antichain growth}
\quad\Longleftrightarrow\quad
L(G)\text{ is not a chain}.
$$

## Depends on

- [Antichain growth of a language](antichain-growth-of-a-language.md)
- [Partially ordered set](../../../../Order/ordered-sets/partial-order.md)
- [Context-free languages](../../context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)
- [The complexity class P](../../../complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

- [The Kleene star of a prefix-free chain is a chain](kleene-star-of-a-prefix-free-chain.md)

## Expansion

- Define a quasiantichain: a language any two of whose words are either related by the prefix relation or incomparable in the [lexicographic order](antichain-growth-of-a-language.md) (Mestel, 2019, arXiv:1709.08696v5, Section 2, Definition 2).
- Define a language $L$ to have exponential growth if there is $\epsilon>0$ with $\limsup_{n\to\infty}|L_{=n}|/2^{\epsilon n}>0$, where $L_{=n}$ is the set of words of $L$ of length $n$ (Mestel, 2019, arXiv:1709.08696v5, Section 2, Definition 8).
- Prove that the Kleene star of an [antichain](antichain-growth-of-a-language.md) is a quasiantichain (Mestel, 2019, arXiv:1709.08696v5, Section 2, Lemma 6).
- Prove that every quasiantichain with exponential growth contains an antichain with exponential growth (Mestel, 2019, arXiv:1709.08696v5, Section 2, Lemma 12).
- Prove that for incomparable words $u,v\in\Sigma^*$, the words $u0$ and $v0$ are incomparable (stated without proof in Mestel, 2019, arXiv:1709.08696v5, Section 5, proof of Lemma 39).
- Prove that for incomparable words $u,v\in\Sigma^*$, the language $\{u0,v0\}^*$ has exponential growth (used without proof in Mestel, 2019, arXiv:1709.08696v5, Section 5, proof of Lemma 39).
- Prove that if a language $L\subseteq\Sigma^*$ is a chain then $L0$ is a prefix-free chain (stated without proof in Mestel, 2019, arXiv:1709.08696v5, Section 5, proof of Lemma 39).
- Prove that from a context-free grammar $H$ and a word $w$ a context-free grammar for $L(H)w$ can be computed in polynomial time (stated without proof in Mestel, 2019, arXiv:1709.08696v5, Section 5, proof of Lemma 37).
- Prove that from a context-free grammar $H$ a context-free grammar for $L(H)^*$ can be computed in polynomial time (used without proof in Mestel, 2019, arXiv:1709.08696v5, Section 5, proof of Lemma 39).

## Sources

- D. Mestel, "Widths of Regular and Context-Free Languages", in *39th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2019)*, Leibniz International Proceedings in Informatics 150, Schloss Dagstuhl–Leibniz-Zentrum für Informatik, 2019, article 49, doi:[10.4230/LIPIcs.FSTTCS.2019.49](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.49); read as [arXiv:1709.08696v5](https://arxiv.org/abs/1709.08696v5), Section 5, Lemma 39 and its proof; Section 2, Definitions 2 and 8, Lemmas 6 and 12.
- Mestel, arXiv:1709.08696v5 (2019), read; published as the work cited above.
