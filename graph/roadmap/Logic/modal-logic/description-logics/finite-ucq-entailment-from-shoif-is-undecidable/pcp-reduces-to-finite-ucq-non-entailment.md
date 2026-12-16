# A Post correspondence instance has a solution if and only if its SHOIF knowledge base does not finitely entail its two queries

Let $\mathbb P$ be a finite list of [dominoes](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md) over $\{a, b\}$ with [nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md), and let $\mathcal K_{\mathbb P}$, $q_1$ and $q_2$ be its [SHOIF knowledge base and its two queries](pcp-knowledge-base.md). Then $\mathbb P$ has a [PCP solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md), that is, is a [solvable instance of the Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md), if and only if $\mathcal K_{\mathbb P}$ does not [finitely entail](finite-entailment.md) the [union of conjunctive queries](unions-of-conjunctive-queries.md) $\{q_1, q_2\}$, that is, if and only if some [model](models-of-shoif-knowledge-bases.md) of $\mathcal K_{\mathbb P}$ with a finite domain satisfies neither $q_1$ nor $q_2$.

## Remarks

The page states Theorem 10 of the source (p. 252). In its Definition 3 (p. 250), a solution sequence of $\mathbb P$ is a finite nonempty sequence $i_1, \dots, i_n$ of indices in $\{1, \dots, \mu\}$ with $g_{i_1} \cdots g_{i_n} = g'_{i_1} \cdots g'_{i_n}$, and the Post correspondence problem asks whether a given $\mathbb P$ has one. The page reads a positive answer to $\mathbb P$ as $\mathbb P$ having a solution sequence $i_1, \dots, i_n$, that is, the PCP solution $(g_{i_1}, g'_{i_1}), \dots, (g_{i_n}, g'_{i_n})$ of the list.

## Depends on

- [The SHOIF knowledge base and the two queries of a Post correspondence instance](pcp-knowledge-base.md)
- [Domino (Post correspondence problem)](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [PCP solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)
- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [Finite entailment of conjunctive queries and of unions of conjunctive queries](finite-entailment.md)
- [Unions of conjunctive queries](unions-of-conjunctive-queries.md)
- [Models of SHOIF knowledge bases](models-of-shoif-knowledge-bases.md)

## Proof depends on

- [Every solution model extends to a model of the SHOIF knowledge base that satisfies neither query](solution-models-extend-to-counter-models.md)
- [Every finite model of the SHOIF knowledge base that satisfies neither query is isomorphic to a solution model](finite-counter-models-are-solution-models.md)

## Sources

- S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: Definition 3, p. 250, Lemmas 7 and 8 and their proofs, pp. 251–252, and Theorem 10 and its proof, p. 252.
