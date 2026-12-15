# A polynomial-time chain construction for two context-free grammars

Let $G_1$ and $G_2$ be [context-free grammars](../../context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md) over a finite alphabet $\Sigma$. Extend $\Sigma$ by two distinct new letters $0$ and $1$. Equip $\widetilde{\Sigma}=\Sigma\cup\{0,1\}$ with a [partial order](../../../../Order/ordered-sets/partial-order.md) whose restriction to $\Sigma$ is an arbitrary linear order, in which every letter of $\Sigma$ is below both $0$ and $1$, and in which $0$ and $1$ are incomparable.

A context-free grammar $\widetilde{G}$ over $\widetilde{\Sigma}$ satisfying

$$
L(\widetilde{G})=L(G_1)0\cup L(G_2)1
$$

can be constructed in [polynomial time](../../../complexity-classes/the-classes-p-np-and-conp/p.md). In the induced [lexicographic order](antichain-growth-of-a-language.md),

$$
L(\widetilde{G})\text{ is a chain}
\quad\Longleftrightarrow\quad
L(G_1)\cap L(G_2)=\varnothing.
$$

## Depends on

- [Antichain growth of a language](antichain-growth-of-a-language.md)
- [Partially ordered set](../../../../Order/ordered-sets/partial-order.md)
- [Context-free languages](../../context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)
- [The complexity class P](../../../complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

None.

## Expansion

- Prove that $L(\widetilde G)$ is a chain if and only if $L(G_1)\cap L(G_2)=\varnothing$ (stated without proof in Mestel, Section 5, proof of Lemma 37).
- Prove that a context-free grammar generating $L(G_1)0\cup L(G_2)1$ can be computed from $G_1$ and $G_2$ in polynomial time (stated without proof in Mestel, Section 5, Lemma 37).

## Sources

- D. Mestel, "Widths of Regular and Context-Free Languages", in *39th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2019)*, Leibniz International Proceedings in Informatics 150, Schloss Dagstuhl–Leibniz-Zentrum für Informatik, 2019, article 49, doi:[10.4230/LIPIcs.FSTTCS.2019.49](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.49); read as [arXiv:1709.08696v5](https://arxiv.org/abs/1709.08696v5), Section 5, Lemma 37 and its proof.
