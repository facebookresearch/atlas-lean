# Every solution model extends to a model of the SHOIF knowledge base that satisfies neither query

Let $\mathbb P$ be a finite list of [dominoes](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md) over $\{a, b\}$ with [nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md), let $\mathcal K_{\mathbb P}$, $q_1$ and $q_2$ be its [SHOIF knowledge base and its two queries](pcp-knowledge-base.md), and let $\mathcal I$ be a [solution model](solution-models.md) for $\mathbb P$. Then there is a [SHOIF interpretation](shoif-interpretations.md) $\mathcal I'$ with $\Delta^{\mathcal I'} = \Delta^{\mathcal I}$ that interprets the names listed in the definition of solution models as $\mathcal I$ does, is a [model](models-of-shoif-knowledge-bases.md) of $\mathcal K_{\mathbb P}$ and does not [satisfy](unions-of-conjunctive-queries.md) the union of conjunctive queries $\{q_1, q_2\}$.

## Remarks

The source states: "Lemma 7. Let $\mathbb P$ be a PCP instance, and let $\mathcal I$ be a corresponding solution model. Then $\mathcal I$ can be extended into a model $\mathcal I'$ of $\mathcal K_{\mathbb P}$ such that $\mathcal I' \not\models \{\mathfrak q_1, \mathfrak q_2\}$." (p. 251). The page reads "extended" as keeping the domain of $\mathcal I$ and the interpretation of the names that Definition 6 fixes.

## Depends on

- [Solution models of a Post correspondence instance](solution-models.md)
- [The SHOIF knowledge base and the two queries of a Post correspondence instance](pcp-knowledge-base.md)
- [Domino (Post correspondence problem)](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [Interpretations of SHOIF roles and concepts](shoif-interpretations.md)
- [Models of SHOIF knowledge bases](models-of-shoif-knowledge-bases.md)
- [Unions of conjunctive queries](unions-of-conjunctive-queries.md)

## Sources

- S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: Lemma 7, p. 251.
