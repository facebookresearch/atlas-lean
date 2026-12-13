# A Post correspondence instance has a solution if and only if its SROIF⁻ knowledge base does not finitely entail a one-atom query

Let $\mathbb P$ be a finite list of [dominoes](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md) over $\{a, b\}$ with [nonempty words](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md), and let $\mathcal K'_{\mathbb P}$ be its [SROIF⁻ knowledge base with the badcycle axioms](pcp-knowledge-base-is-sroif-minus.md), the [SHOIF knowledge base of $\mathbb P$](../pcp-knowledge-base.md) together with the axioms $\mathit{word} \sqsubseteq \mathit{badcycle}$ and $\mathit{corr} \circ \mathit{word} \circ \mathit{corr}^- \circ \mathit{word} \sqsubseteq \mathit{badcycle}$. Then $\mathbb P$ has a [PCP solution](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md), that is, is a [solvable instance of the Post correspondence problem](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md), if and only if $\mathcal K'_{\mathbb P}$ does not [finitely entail](../finite-entailment.md) the [conjunctive query](../conjunctive-queries.md) $\{\mathit{badcycle}(x, x)\}$, for a variable $x$.

## Remarks

The source states: "Theorem 12. Let $\mathbb P$ be a PCP instance and let $\mathcal K'_{\mathbb P}$ be the $\mathcal{SROIF}^-$ KB consisting of Axioms 1–24. Then the answer to $\mathbb P$ is "yes" if and only if $\mathcal K'_{\mathbb P} \not\models_{\mathrm{fin}} \{\mathit{badcycle}(x, x)\}$." (p. 253). The page reads "the answer to $\mathbb P$ is "yes"" as $\mathbb P$ having a PCP solution, as on the page for [Theorem 10](../pcp-reduces-to-finite-ucq-non-entailment.md).

## Depends on

- [The knowledge base of a Post correspondence instance with the badcycle axioms is a SROIF⁻ knowledge base](pcp-knowledge-base-is-sroif-minus.md)
- [The SHOIF knowledge base and the two queries of a Post correspondence instance](../pcp-knowledge-base.md)
- [Domino (Post correspondence problem)](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [PCP solution](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)
- [The Post correspondence problem](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [Conjunctive queries and their matches in SHOIF interpretations](../conjunctive-queries.md)
- [Finite entailment of conjunctive queries and of unions of conjunctive queries](../finite-entailment.md)

## Proof depends on

- [A Post correspondence instance has a solution if and only if its SHOIF knowledge base does not finitely entail its two queries](../pcp-reduces-to-finite-ucq-non-entailment.md)
- [Forbidding badcycle loops excludes matches of both queries](badcycle-loops-detect-both-queries.md)

## Sources

- S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: the section "Finite CQ Entailment in SROIF⁻" and Theorem 12, p. 253.
