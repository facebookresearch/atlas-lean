# Forbidding badcycle loops excludes matches of both queries

Let $\mathbb P$ be a finite list of [dominoes](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md) over $\{a, b\}$ with [nonempty words](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md), let $\mathcal K_{\mathbb P}$, $q_1$ and $q_2$ be its [SHOIF knowledge base and its two queries](../pcp-knowledge-base.md), and let $\mathcal K'_{\mathbb P}$ be its [SROIF⁻ knowledge base with the badcycle axioms](pcp-knowledge-base-is-sroif-minus.md) (23) and (24). Then $\mathcal K'_{\mathbb P}$ does not [finitely entail](../finite-entailment.md) the [conjunctive query](../conjunctive-queries.md) $\{\mathit{badcycle}(x, x)\}$, for a variable $x$, if and only if $\mathcal K_{\mathbb P}$ does not finitely entail the [union of conjunctive queries](../unions-of-conjunctive-queries.md) $\{q_1, q_2\}$.

## Remarks

The source's argument for Theorem 12 is a single sentence (p. 253): it calls it evident that excluding $\mathit{badcycle}$-loops, that is, requiring that the one-atom conjunctive query $\{\mathit{badcycle}(x, x)\}$ be unsatisfied, is what it takes for an interpretation to satisfy neither $\mathfrak q_1$ nor $\mathfrak q_2$. The page reads this sentence as the equivalence above between the two finite non-entailments.

## Depends on

- [The SHOIF knowledge base and the two queries of a Post correspondence instance](../pcp-knowledge-base.md)
- [The knowledge base of a Post correspondence instance with the badcycle axioms is a SROIF⁻ knowledge base](pcp-knowledge-base-is-sroif-minus.md)
- [Domino (Post correspondence problem)](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [Conjunctive queries and their matches in SHOIF interpretations](../conjunctive-queries.md)
- [Unions of conjunctive queries](../unions-of-conjunctive-queries.md)
- [Finite entailment of conjunctive queries and of unions of conjunctive queries](../finite-entailment.md)

## Sources

- S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: the section *Finite CQ Entailment in SROIF⁻*, p. 253.
