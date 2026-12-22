# Every finite model of the SHOIF knowledge base that satisfies neither query is isomorphic to a solution model

Let $\mathbb P$ be a finite list of [dominoes](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md) over $\{a, b\}$ with [nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md), and let $\mathcal K_{\mathbb P}$, $q_1$ and $q_2$ be its [SHOIF knowledge base and its two queries](pcp-knowledge-base.md). Let $\mathcal I$ be a [model](models-of-shoif-knowledge-bases.md) of $\mathcal K_{\mathbb P}$ whose domain $\Delta^{\mathcal I}$ is finite and that does not [satisfy](unions-of-conjunctive-queries.md) the union of conjunctive queries $\{q_1, q_2\}$. Then $\mathcal I$ is isomorphic to a [solution model](solution-models.md) $\mathcal J$ for $\mathbb P$ on the names listed in the definition of solution models: there is a bijection $h : \Delta^{\mathcal I} \to \Delta^{\mathcal J}$ such that

- $h(\mathit{start}^{\mathcal I}) = \mathit{start}^{\mathcal J}$ and $h(\mathit{end}^{\mathcal I}) = \mathit{end}^{\mathcal J}$;
- $\{h(\delta) \mid \delta \in A^{\mathcal I}\} = A^{\mathcal J}$ for each of the concept names $A = L_a, L_b, \mathit{New}, \mathit{New}', \mathit{New}_1, \dots, \mathit{New}_\mu, \mathit{New}'_1, \dots, \mathit{New}'_\mu$;
- $\{(h(\delta), h(\delta')) \mid (\delta, \delta') \in r^{\mathcal I}\} = r^{\mathcal J}$ for $r = \mathit{next}$ and $r = \mathit{corr}$.

## Remarks

The page states Lemma 8 of the source (p. 251). The source does not define isomorphic interpretations, and its solution models (Definition 6, p. 250) fix only the names listed there; the page adds the notion of isomorphism above, on those names.

## Depends on

- [Solution models of a Post correspondence instance](solution-models.md)
- [The SHOIF knowledge base and the two queries of a Post correspondence instance](pcp-knowledge-base.md)
- [Domino (Post correspondence problem)](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [Models of SHOIF knowledge bases](models-of-shoif-knowledge-bases.md)
- [Unions of conjunctive queries](unions-of-conjunctive-queries.md)

## Proof depends on

- [Counting through a map that is injective on a finite set](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card-le-card-of-inj-on.md)
- [Every point of a finite set is periodic under an injective map of the set to itself](../../../../Dynamics/topological-symbolic-dynamics/periodic-points-and-minimal-periods/every-point-periodic-under-injective-finite-self-map.md)

## Sources

- S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: Definition 6, p. 250, and Lemma 8 and its proof, pp. 251–252.
