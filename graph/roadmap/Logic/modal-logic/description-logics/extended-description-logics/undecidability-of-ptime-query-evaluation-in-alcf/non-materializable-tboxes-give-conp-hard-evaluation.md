# ALCFI-TBoxes that are not ELIQ-materializable have coNP-hard ELIQ evaluation

If an [$\mathcal{ALCFI}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md) $\mathcal T$ is not ELIQ-[materializable](materializable-tboxes.md), then [ELIQ-evaluation w.r.t. $\mathcal T$ is coNP-hard](ptime-and-conp-hard-query-evaluation.md). If an $\mathcal{ALCF}$-TBox $\mathcal T$ is not ELQ-materializable, then ELQ-evaluation w.r.t. $\mathcal T$ is coNP-hard.

## Remarks

The source states: "Theorem 3.11. If an $\mathcal{ALCFI}$-TBox $\mathcal T$ ($\mathcal{ALCF}$-TBox $\mathcal T$) is not materializable, then ELIQ-evaluation (ELQ-evaluation) w.r.t. $\mathcal T$ is coNP-hard." (p. 16). Its proof begins: "The proof is by reduction of 2+2-SAT, a variant of propositional satisfiability that was first introduced by Schaerf as a tool for establishing lower bounds for the data complexity of query answering in a DL context [Sch93]." and continues "Since $\mathcal T$ is not materializable, by Theorem 3.10 it does not have the ABox disjunction property." (p. 16). The page reads "not materializable" as not ELIQ-materializable, and not ELQ-materializable for $\mathcal{ALCF}$-TBoxes, the form of Theorem 3.10 that the proof applies.

The source's claims beyond the statement above. "The converse of Theorem 3.11 fails, i.e., there are TBoxes that are materializable, but for which ELIQ-evaluation is coNP-hard." (p. 18).

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [Materializations and materializable TBoxes](materializable-tboxes.md)
- [Query evaluation in PTime and coNP-hard query evaluation with respect to a TBox](ptime-and-conp-hard-query-evaluation.md)
- [EL and ELI instance queries](el-and-eli-instance-queries.md)

## Proof depends on

- [Materializability and the ABox disjunction property](materializability-and-the-abox-disjunction-property.md)
- [The ABox disjunction property](abox-disjunction-property.md)
- [Polynomial many-one reductions also reduce complements](../../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/compl.md)
- [Transitivity of polynomial-time many-one reductions](../../../../../TheoryOfComputation/np-completeness/satisfiability/3-satisfiability/poly-many-one-red-trans.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 3.2, pp. 16–18 (Theorem 3.11 and its proof, and the remark after it).
