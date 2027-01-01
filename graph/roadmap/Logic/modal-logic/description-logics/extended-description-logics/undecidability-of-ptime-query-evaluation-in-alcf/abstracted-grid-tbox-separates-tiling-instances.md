# The abstracted grid TBox with a disjunction is coNP-hard and not materializable if the instance admits a tiling, and monadic Datalog≠-rewritable if not

Let $\mathfrak P$ be a [finite rectangle tiling](finite-rectangle-tiling-problem.md) instance with [grid TBox](grid-tbox-of-a-tiling-problem.md) $\mathcal T_{\mathfrak P}$ and signature $\Sigma_g$. Take two concept names $B_1$ and $B_2$ not occurring in $\mathcal T_{\mathfrak P}$, put $\mathcal T = \mathcal T_{\mathfrak P} \cup \{A \sqsubseteq B_1 \sqcup B_2\}$ and $\Sigma = \Sigma_g \cup \{B_1, B_2\}$, and write $\mathcal T' \cup \mathcal T^{\exists}$ for the [enriched $\Sigma$-abstraction](enriched-abstractions.md) of $\mathcal T$, which is an [$\mathcal{ALCF}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md).

1. When $\mathfrak P$ admits a tiling, $\mathcal T' \cup \mathcal T^{\exists}$ is not [materializable](materializable-tboxes.md), and [CQ-evaluation w.r.t. $\mathcal T' \cup \mathcal T^{\exists}$ is coNP-hard](ptime-and-conp-hard-query-evaluation.md).
2. When $\mathfrak P$ admits no tiling, $\mathcal T' \cup \mathcal T^{\exists}$ is, for CQ, monadic [$\mathrm{Datalog}^{\neq}$-rewritable](datalog-rewritable-tboxes.md).

The source states that, when $\mathfrak P$ admits no tiling, $\mathcal T' \cup \mathcal T^{\exists}$ is moreover materializable (Lemma 7.2 (2), p. 39); its printed proof of Point (2) gives no argument for this (pp. 39–40). Here materializable means PEQ-materializable.

## Remarks

The source's claims beyond the statement above. In its proof of Point (1) the source derives that $\mathcal T' \cup \mathcal T^{\exists}$ lacks the ABox disjunction property, and in its proof of Point (2) it builds a monadic $\mathrm{Datalog}^{\neq}$-rewriting of $(\mathcal T' \cup \mathcal T^{\exists}, q)$ for each PEQ $q$ (pp. 39–40). The source states Point (2) as monadic $\mathrm{Datalog}^{\neq}$-rewritability of CQ-evaluation w.r.t. $\mathcal T' \cup \mathcal T^{\exists}$, which the page reads as monadic $\mathrm{Datalog}^{\neq}$-rewritability for CQ in the sense of Definition 2.6 (p. 9), and the page reads materializability as PEQ-materializability, the convention the source adopts after its Theorem 3.9 (p. 15).

The proof applies Lemma 6.7 to $\mathcal T$, an $\mathcal{ALCF}$-TBox, in both points (pp. 39–40), but the source states and proves that lemma only for $\mathcal{ALCI}$-TBoxes (p. 34), and so does [Properties of enriched abstractions](properties-of-enriched-abstractions.md). The materializability claim after Point (2) has no printed argument; in its Example 6.6 the source asserts that Lemma 6.7 makes the enriched abstraction of the example's TBox materializable (p. 33).

## Depends on

- [The finite rectangle tiling problem](finite-rectangle-tiling-problem.md)
- [The grid TBox of a finite rectangle tiling problem](grid-tbox-of-a-tiling-problem.md)
- [Abstractions and enriched abstractions of TBoxes](enriched-abstractions.md)
- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [ABoxes and their models under the standard name assumption](aboxes-under-the-standard-name-assumption.md)
- [Positive existential and conjunctive queries over concept and role names](positive-existential-and-conjunctive-queries.md)
- [Query evaluation in PTime and coNP-hard query evaluation with respect to a TBox](ptime-and-conp-hard-query-evaluation.md)
- [TBoxes rewritable into Datalog with inequalities](datalog-rewritable-tboxes.md)
- [Materializations and materializable TBoxes](materializable-tboxes.md)

## Proof depends on

- [The grid TBox admits trivial models and is extensional on its signature](grid-tbox-properties/grid-tbox-trivial-models-and-extensionality.md)
- [Inconsistency of $\Sigma_g$-ABoxes w.r.t. the grid TBox is monadic Datalog≠-rewritable](grid-tbox-properties/grid-tbox-inconsistency-is-monadic-datalog-rewritable.md)
- [Decomposition of consistent $\Sigma_g$-ABoxes w.r.t. the grid TBox into closed grid ABoxes](grid-tbox-properties/grid-tbox-decomposition-of-consistent-aboxes.md)
- [Grid ABoxes of a finite rectangle tiling problem](grid-aboxes.md)
- [Properties of enriched abstractions](properties-of-enriched-abstractions.md)
- [The ABox disjunction property](abox-disjunction-property.md)
- [Materializability and the ABox disjunction property](materializability-and-the-abox-disjunction-property.md)
- [ALCFI-TBoxes that are not ELIQ-materializable have coNP-hard ELIQ evaluation](non-materializability-implies-conp-hardness.md)
- [EL and ELI instance queries](el-and-eli-instance-queries.md)
- [Datalog programs with inequalities over ABoxes](datalog-programs-with-inequalities.md)
- [TBoxes that admit trivial models](tboxes-admitting-trivial-models.md)
- [Σ-extensional TBoxes](sigma-extensional-tboxes.md)
- [Visible facts and common materializations for enriched ALCF abstractions](visible-facts-and-materializations-for-alcf-abstractions.md)

## Expansion

Point (2) still needs a monadic $\mathrm{Datalog}^{\neq}$-rewriting theorem with an explicit restriction on the input signature.

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 7, pp. 39–40 (Lemma 7.2 and its proof); Section 6, pp. 33–34 (Example 6.6 and Lemma 6.7); Section 2, p. 9 (Definition 2.6); and Section 3, p. 15 (the convention on materializability).
