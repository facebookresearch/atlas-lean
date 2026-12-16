# The abstracted grid TBox with a disjunction is coNP-hard and not materializable if the instance admits a tiling, and monadic Datalog≠-rewritable and materializable if not

Let $\mathfrak P$ be a [finite rectangle tiling](finite-rectangle-tiling-problem.md) instance with [grid TBox](grid-tbox-of-a-tiling-problem.md) $\mathcal T_{\mathfrak P}$ and signature $\Sigma_g$. Take two concept names $B_1$ and $B_2$ not occurring in $\mathcal T_{\mathfrak P}$, put $\mathcal T = \mathcal T_{\mathfrak P} \cup \{A \sqsubseteq B_1 \sqcup B_2\}$ and $\Sigma = \Sigma_g \cup \{B_1, B_2\}$, and write $\mathcal T' \cup \mathcal T^{\exists}$ for the [enriched $\Sigma$-abstraction](enriched-abstractions.md) of $\mathcal T$, which is an [$\mathcal{ALCF}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md).

1. When $\mathfrak P$ admits a tiling, $\mathcal T' \cup \mathcal T^{\exists}$ is not [materializable](materializable-tboxes.md), and [CQ-evaluation w.r.t. $\mathcal T' \cup \mathcal T^{\exists}$ is coNP-hard](ptime-and-conp-hard-query-evaluation.md).
2. When $\mathfrak P$ admits no tiling, $\mathcal T' \cup \mathcal T^{\exists}$ is materializable, and for CQ it is monadic [$\mathrm{Datalog}^{\neq}$-rewritable](datalog-rewritable-tboxes.md).

Here materializable means PEQ-materializable.

## Remarks

The source's claims beyond the statement above. In the proof of Point (1) the source shows that $\mathcal T' \cup \mathcal T^{\exists}$ lacks the ABox disjunction property, and in the proof of Point (2) it constructs a monadic $\mathrm{Datalog}^{\neq}$-rewriting of $(\mathcal T' \cup \mathcal T^{\exists}, q)$ for each PEQ $q$; that proof gives no separate argument for materializability (p. 39). The source states Point (2) as monadic $\mathrm{Datalog}^{\neq}$-rewritability of CQ-evaluation w.r.t. $\mathcal T' \cup \mathcal T^{\exists}$, which the page reads as monadic $\mathrm{Datalog}^{\neq}$-rewritability for CQ in the sense of Definition 2.6 (p. 9), and the page reads materializability as PEQ-materializability, the convention the source adopts after its Theorem 3.9 (p. 15).

## Depends on

- [The finite rectangle tiling problem](finite-rectangle-tiling-problem.md)
- [The grid TBox of a finite rectangle tiling problem](grid-tbox-of-a-tiling-problem.md)
- [Abstractions and enriched abstractions of TBoxes](enriched-abstractions.md)
- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [Query evaluation in PTime and coNP-hard query evaluation with respect to a TBox](ptime-and-conp-hard-query-evaluation.md)
- [TBoxes rewritable into Datalog with inequalities](datalog-rewritable-tboxes.md)
- [Materializations and materializable TBoxes](materializable-tboxes.md)

## Proof depends on

- [Properties of the grid TBox](properties-of-the-grid-tbox.md)
- [Grid ABoxes of a finite rectangle tiling problem](grid-aboxes.md)
- [Properties of enriched abstractions](properties-of-enriched-abstractions.md)
- [The ABox disjunction property](abox-disjunction-property.md)
- [Materializability and the ABox disjunction property](materializability-and-the-abox-disjunction-property.md)
- [ALCFI-TBoxes that are not ELIQ-materializable have coNP-hard ELIQ evaluation](non-materializable-tboxes-give-conp-hard-evaluation.md)
- [EL and ELI instance queries](el-and-eli-instance-queries.md)
- [Datalog programs with inequalities over ABoxes](datalog-programs-with-inequalities.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 7, pp. 39–40 (Lemma 7.2 and its proof).
