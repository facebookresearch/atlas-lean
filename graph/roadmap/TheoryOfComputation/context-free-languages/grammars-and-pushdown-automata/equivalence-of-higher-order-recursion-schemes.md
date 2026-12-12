# Tree equivalence of higher-order recursion schemes

Given two higher-order recursion schemes of order at least $2$ over a finite ranked alphabet, is it decidable whether they generate the same potentially infinite ordered ranked tree?

A *higher-order recursion scheme* (HORS) over a finite ranked alphabet $\Sigma$ is a finite, simply typed recursive program whose terminal symbols are the tree constructors of $\Sigma$ and whose nonterminals may take function-typed parameters up to a finite type order $k$. Unfolding its rewriting rules from a distinguished start symbol of base type produces a unique (potentially infinite) $\Sigma_\bot$-labelled tree $\operatorname{BT}(G)$, where $\bot$ marks positions at which no terminal head constructor is ever exposed. Two schemes $G_1$ and $G_2$ are *tree equivalent* if $\operatorname{BT}(G_1) = \operatorname{BT}(G_2)$ (same label at every tree address, ignoring the number of unfolding steps). At order $1$, tree equivalence is decidable via language equivalence of deterministic pushdown automata (Sénizergues); the general higher-order problem (order $k \ge 2$) is the higher-order tree equivalence problem.

## Depends on

None.

## Proof depends on

None.

## Expansion

This node records an open decision problem. A good expansion adds separate settled pages for: simple types and their orders, higher-order recursion schemes and their generated value trees $\operatorname{BT}(G)$, the equivalence between safe/general HORS and collapsible higher-order pushdown automata, Sénizergues's decidability theorem for order-$1$ deterministic pushdown automata, Ong's decidability theorem for MSO model checking of HORS trees, and the undecidability of strong bisimilarity for nondeterministic order-$2$ pushdown automata (Broadbent and Göller). This page stays a question until a settling source resolves it.

## What would settle it

Either a terminating algorithm deciding $\operatorname{BT}(G_1) = \operatorname{BT}(G_2)$ for all higher-order recursion schemes (or for every fixed order $k \ge 2$), or a refereed proof that tree equality is undecidable at some fixed order $k \ge 2$ (along with determining the exact boundary between decidable and undecidable orders). Undecidability of bisimilarity for nondeterministic higher-order pushdown processes does not by itself settle deterministic tree equality.

## Status

Refereed surveys and conference papers (Ong 2015, Clairambault and Murawski 2013, Jochems 2021) state higher-order tree equivalence for order $k \ge 2$ as a long-standing open problem; this page does not certify its present status.

An unrefereed preprint by Xiao and Sun (arXiv:2610.39678v1, October 2026) claims that tree equality of higher-order recursion schemes is undecidable and $\Pi^0_1$-complete already for safe, productive schemes of order at most $4$ over one nullary and one binary constructor, while explicitly leaving orders $2$ and $3$ open. The source is an unrefereed preprint.

## Sources

- C.-H. L. Ong, "Higher-Order Model Checking: An Overview", *Proceedings of the 30th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2015)*, IEEE, 2015, pp. 1–15, doi:10.1109/LICS.2015.9 (higher-order recursion schemes, model checking, and open status of tree equivalence).
- J. Jochems, "Reducing Higher-Order Recursion Scheme Equivalence to Coinductive Higher-Order Constrained Horn Clauses", *EPTCS* 344, 2021, pp. 36–64, doi:10.4204/EPTCS.344.4 (formulation and open status of HORS tree equivalence).
- M. Xiao and Y. Sun, "Tree Equivalence of Higher-Order Recursion Schemes Is Undecidable", arXiv:2610.39678v1, October 2026, <https://arxiv.org/abs/2610.39678>: Abstract, Section 1 (definitions, order-$1$ decidability, and open background), and concluding remarks on the order-$3$ boundary (unrefereed preprint).
