# The knowledge base of a Post correspondence instance with the badcycle axioms is a SROIF⁻ knowledge base

Let $\mathbb P$ be a finite list of [dominoes](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md) over $\{a, b\}$ with [nonempty words](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md), and let $\mathcal K_{\mathbb P}$ be its [SHOIF knowledge base](../pcp-knowledge-base.md), with the names that page assumes. The page assumes a further non-simple role name $\mathit{badcycle}$, distinct from $\mathit{word}$. Let $\mathcal K'_{\mathbb P}$ be $\mathcal K_{\mathbb P}$ together with the [complex role inclusion axioms](sroif-minus-knowledge-bases.md)

$$
(23)\quad \mathit{word} \sqsubseteq \mathit{badcycle}, \qquad (24)\quad \mathit{corr} \circ \mathit{word} \circ \mathit{corr}^- \circ \mathit{word} \sqsubseteq \mathit{badcycle}.
$$

Then $\mathcal K'_{\mathbb P}$ meets the simplicity and regularity constraints, so that it is a [SROIF⁻ knowledge base](sroif-minus-knowledge-bases.md).

## Remarks

The source introduces the axioms with: "So we can define a new role $\mathit{badcycle}$ that spans role chains which, if we identified their first and their last elements would lead to $\mathfrak q_1$ or $\mathfrak q_2$ being satisfied." (p. 253), and continues after Axioms (23) and (24): "Note that these axioms are in accordance with the mentioned global constraints." (p. 253). Its Theorem 12 calls $\mathcal K'_{\mathbb P}$ "the $\mathcal{SROIF}^-$ KB consisting of Axioms 1–24" (p. 253). The page adds that $\mathit{badcycle}$ is a non-simple role name distinct from $\mathit{word}$, which the simplicity constraint requires for Axiom (24).

## Depends on

- [The SHOIF knowledge base and the two queries of a Post correspondence instance](../pcp-knowledge-base.md)
- [SROIF⁻ knowledge bases](sroif-minus-knowledge-bases.md)
- [Domino (Post correspondence problem)](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)

## Sources

- S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: the section "Finite CQ Entailment in SROIF⁻", Axioms (23) and (24) and Theorem 12, p. 253.
