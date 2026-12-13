# The abstracted grid TBox with a disjunction is coNP-hard and not materializable if the instance admits a tiling, and monadic Datalog≠-rewritable and materializable if not

Let $\mathfrak P$ be an instance of the [finite rectangle tiling problem](finite-rectangle-tiling-problem.md) with [grid TBox](grid-tbox-of-a-tiling-problem.md) $\mathcal T_{\mathfrak P}$ and signature $\Sigma_g$, let $B_1$ and $B_2$ be concept names that do not occur in $\mathcal T_{\mathfrak P}$, let $\mathcal T = \mathcal T_{\mathfrak P} \cup \{A \sqsubseteq B_1 \sqcup B_2\}$ and $\Sigma = \Sigma_g \cup \{B_1, B_2\}$, and let $\mathcal T' \cup \mathcal T^{\exists}$ be the [enriched $\Sigma$-abstraction](enriched-abstractions.md) of $\mathcal T$, an [$\mathcal{ALCF}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md).

1. If $\mathfrak P$ admits a tiling, then [CQ-evaluation w.r.t. $\mathcal T' \cup \mathcal T^{\exists}$ is coNP-hard](ptime-and-conp-hard-query-evaluation.md) and $\mathcal T' \cup \mathcal T^{\exists}$ is not [materializable](materializable-tboxes.md).
2. If $\mathfrak P$ does not admit a tiling, then $\mathcal T' \cup \mathcal T^{\exists}$ is monadic [$\mathrm{Datalog}^{\neq}$-rewritable](datalog-rewritable-tboxes.md) for CQ and materializable.

Here materializable means PEQ-materializable.

## Remarks

The source states: "Let $\mathcal T = \mathcal T_{\mathfrak P} \cup \{A \sqsubseteq B_1 \sqcup B_2\}$, where $B_1$ and $B_2$ are fresh concept names. Set $\Sigma = \Sigma_g \cup \{B_1, B_2\}$ and let $\mathcal T' \cup \mathcal T^{\exists}$ be the enriched $\Sigma$-abstraction of $\mathcal T$." and "Lemma 7.2. (1) If $\mathfrak P$ admits a tiling, then CQ-evaluation w.r.t. $\mathcal T' \cup \mathcal T^{\exists}$ is coNP-hard and $\mathcal T' \cup \mathcal T^{\exists}$ is not materializable. (2) If $\mathfrak P$ does not admit a tiling, then CQ-evaluation w.r.t. $\mathcal T' \cup \mathcal T^{\exists}$ is monadic $\mathrm{Datalog}^{\neq}$-rewritable and $\mathcal T' \cup \mathcal T^{\exists}$ is materializable." (p. 39). The page reads "CQ-evaluation w.r.t. $\mathcal T' \cup \mathcal T^{\exists}$ is monadic $\mathrm{Datalog}^{\neq}$-rewritable" as monadic $\mathrm{Datalog}^{\neq}$-rewritability for CQ in the sense of Definition 2.6 (p. 9), and materializability as PEQ-materializability, following "Because of Theorem 3.9, we sometimes speak of materializability without reference to a query language and of materializations instead of PEQ-materializations." (p. 15). The printed proof of Point (1) shows that $\mathcal T' \cup \mathcal T^{\exists}$ "does not have the ABox disjunction property" (p. 39), and that of Point (2) builds, for every PEQ $q$, "a monadic $\mathrm{Datalog}^{\neq}$-rewriting $\Pi$ of $(\mathcal T' \cup \mathcal T^{\exists}, q)$" (p. 39). The printed proof of Point (2) builds the rewritings and gives no argument for materializability.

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
