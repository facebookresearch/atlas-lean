# Every solution model extends to a model of the SHOIF knowledge base that satisfies neither query

Let $\mathbb P$ be a finite list of [dominoes](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md) over $\{a, b\}$ with [nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md), let $\mathcal K_{\mathbb P}$, $q_1$ and $q_2$ be its [SHOIF knowledge base and its two queries](pcp-knowledge-base.md), and let $\mathcal I$ be a [solution model](solution-models.md) for $\mathbb P$. Then there is a [SHOIF interpretation](shoif-interpretations.md) $\mathcal I'$ with $\Delta^{\mathcal I'} = \Delta^{\mathcal I}$ that interprets the names listed in the definition of solution models as $\mathcal I$ does, is a [model](models-of-shoif-knowledge-bases.md) of $\mathcal K_{\mathbb P}$ and does not [satisfy](unions-of-conjunctive-queries.md) the union of conjunctive queries $\{q_1, q_2\}$.

## Remarks

The page states Lemma 7 of the source (p. 251), reading the extension of $\mathcal I$ to $\mathcal I'$ as keeping the domain of $\mathcal I$ and the interpretation of the names that Definition 6 fixes. As printed, the proof of Lemma 7 (p. 251) interprets $\mathit{word}$ in $\mathcal I'$ by a relation that contains every pair $(v, v)$, so that $\mathcal I'$ satisfies $q_1$; the source's description of $\mathit{word}$ before Axioms (21) and (22) (p. 251) and the caption of Figure 2 (p. 252) make $\mathit{word}$ the transitive closure of $\mathit{next}$ instead, and #49712 records the repair.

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
