# The Kleene star of a prefix-free chain is a chain

Let $\Sigma$ be a finite alphabet equipped with a [partial order](../../../../Order/ordered-sets/partial-order.md), and let $L\subseteq\Sigma^*$ be a prefix-free [chain in the induced lexicographic order](antichain-growth-of-a-language.md). Then $L^*$ is a chain.

## Depends on

- [Antichain growth of a language](antichain-growth-of-a-language.md)
- [Partially ordered set](../../../../Order/ordered-sets/partial-order.md)

## Proof depends on

None.

## Expansion

- Prove that for words $w,w_1,w_2$, the words $w_1$ and $w_2$ are comparable in the [lexicographic order](antichain-growth-of-a-language.md) if and only if $ww_1$ and $ww_2$ are (stated without proof in Mestel, 2019, arXiv:1709.08696v5, Section 2, Lemma 3).
- Prove that for words $w_1,w_2,w_1',w_2'$ such that neither of $w_1,w_2$ is a prefix of the other, $w_1w_1'$ and $w_2w_2'$ are comparable in the lexicographic order if and only if $w_1$ and $w_2$ are (stated without proof in Mestel, 2019, arXiv:1709.08696v5, Section 2, Lemma 5).

## Sources

- D. Mestel, "Widths of Regular and Context-Free Languages", in *39th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2019)*, Leibniz International Proceedings in Informatics 150, Schloss Dagstuhl–Leibniz-Zentrum für Informatik, 2019, article 49, doi:[10.4230/LIPIcs.FSTTCS.2019.49](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.49); read as [arXiv:1709.08696v5](https://arxiv.org/abs/1709.08696v5), Section 5, Lemma 38 and its proof; Section 2, Lemmas 3 and 5.
- Mestel, arXiv:1709.08696v5 (2019), read; published as the work cited above.
