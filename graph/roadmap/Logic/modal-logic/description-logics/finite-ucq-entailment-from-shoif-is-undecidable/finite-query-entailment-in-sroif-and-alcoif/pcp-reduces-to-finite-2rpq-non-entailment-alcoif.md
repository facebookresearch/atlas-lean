# A Post correspondence instance has a solution if and only if its ALCOIF knowledge base does not finitely entail a two-way regular path query

Let $\mathbb P$ be a finite list of [dominoes](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md) over $\{a, b\}$ with [nonempty words](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md), let $\mathcal K_{\mathbb P}$ be its [SHOIF knowledge base](../pcp-knowledge-base.md), with the names that page assumes, and let $\mathcal K''_{\mathbb P}$ be the [ALCOIF knowledge base](alcoif-knowledge-bases.md) of the axioms (1)–(20) of $\mathcal K_{\mathbb P}$. For a [two-way regular path expression](two-way-regular-path-queries.md) $e$ write $e^+$ for $e \cdot e^*$, and write $\cup$ for the union and $\cdot$ for the concatenation of regular expressions, with concatenation binding more tightly than union. Then $\mathbb P$ has a [PCP solution](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md), that is, is a [solvable instance of the Post correspondence problem](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md), if and only if $\mathcal K''_{\mathbb P}$ does not [finitely entail](two-way-regular-path-queries.md) the [two-way regular path query](two-way-regular-path-queries.md)

$$
(\mathit{next})^+ \cup \mathit{corr} \cdot (\mathit{next})^+ \cdot \mathit{corr}^- \cdot (\mathit{next})^+\,(x, x)
$$

for a variable $x$.

## Remarks

The page states Theorem 15 of the source (p. 253). The source does not define the operators $\cup$, $\cdot$ and $^+$ on 2RPEs; the page reads them as union, concatenation and $e^+ = e \cdot e^*$, with concatenation binding more tightly than union, and reads a positive answer to $\mathbb P$ as $\mathbb P$ having a PCP solution, as on the page for [Theorem 10](../pcp-reduces-to-finite-ucq-non-entailment.md).

## Depends on

- [The SHOIF knowledge base and the two queries of a Post correspondence instance](../pcp-knowledge-base.md)
- [ALCOIF knowledge bases](alcoif-knowledge-bases.md)
- [Two-way regular path queries](two-way-regular-path-queries.md)
- [Domino (Post correspondence problem)](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [PCP solution](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)
- [The Post correspondence problem](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)

## Proof depends on

- [Out-of-order PCP boundaries give a closed two-way path](out-of-order-pcp-boundaries-give-a-closed-two-way-path.md)

## Expansion

Neither of the two routes the source names for Theorem 15 states its steps (p. 253). The first is the automata-theoretic method that reduces conjunctive query entailment from SROIQ knowledge bases to entailment of conjunctive 2RPQs from ALCHOIQ knowledge bases, by modifications of the knowledge base and a rewriting of the query, which the source credits to Kazakov (2008), Demri and de Nivelle (2005) and Ortiz, Rudolph and Šimkus (2011). The source argues that, as the method is modular for most modelling features in use and preserves models and their cardinality, it turns (finite) entailment of one-atom conjunctive queries from SROIF⁻ knowledge bases into (finite) 2RPQ entailment from ALCOIF knowledge bases, and that this reduction gives the theorem (p. 253). The source does not show that the transformation applies to finite models or that it yields $\mathcal K''_{\mathbb P}$ and the query above. The second route, a direct proof that the source describes as a close variant of its preceding proof (p. 253), is not given.

A good expansion adds a page for the missing step, that $\mathcal K''_{\mathbb P}$ does not finitely entail the query above if and only if $\mathcal K_{\mathbb P}$ does not finitely entail $\{q_1, q_2\}$, which [Theorem 10](../pcp-reduces-to-finite-ucq-non-entailment.md) turns into this theorem, from a settled source. Leads:

- Y. Kazakov, *RIQ and SROIQ are harder than SHOIQ*, in *Proceedings of the 11th International Conference on Principles of Knowledge Representation and Reasoning (KR 2008)*, AAAI Press, 2008, pp. 274–284;
- S. Demri and H. de Nivelle, *Deciding regular grammar logics with converse through first-order logic*, *Journal of Logic, Language and Information* 14(3), 2005, pp. 289–329;
- M. Ortiz, S. Rudolph and M. Šimkus, *Query answering in the Horn fragments of the description logics SHOIQ and SROIQ*, in *Proceedings of the 22nd International Joint Conference on Artificial Intelligence (IJCAI 2011)*, 2011, pp. 1039–1044;
- the finite version of the transformation, as the source claims it (p. 253).

For the direct route, the [boundary inversion lemma](out-of-order-pcp-boundaries-give-a-closed-two-way-path.md) shows that on a single finite $\mathit{next}$-chain, an out-of-order correspondence witnesses the second branch of the query. The remaining steps are to construct a finite solution model from a PCP solution and show that it falsifies both branches of the 2RPQ; to show that a finite model $\mathcal I$ of axioms (1)–(20) falsifying $(\mathit{next})^+(x,x)$ is a single directed $\mathit{next}$-chain from $\mathit{start}^{\mathcal I}$ to $\mathit{end}^{\mathcal I}$; and to extract a PCP solution from that chain once $\mathit{corr}$ is known to preserve boundary rank.

## Sources

- S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: the section *Finite 2RPQ Entailment from ALCOIF KBs* and Theorem 15, p. 253.
