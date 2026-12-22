# ALCFI-TBoxes that are not ELIQ-materializable have coNP-hard ELIQ evaluation

If an [$\mathcal{ALCFI}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md) $\mathcal T$ is not ELIQ-[materializable](materializable-tboxes.md), then [ELIQ-evaluation w.r.t. $\mathcal T$ is coNP-hard](ptime-and-conp-hard-query-evaluation.md). If an $\mathcal{ALCF}$-TBox $\mathcal T$ is not ELQ-materializable, then ELQ-evaluation w.r.t. $\mathcal T$ is coNP-hard.

## Remarks

The source's claims beyond the statement above. The proof reduces from Schaerf's 2+2-SAT, a restricted form of the satisfiability problem of propositional logic that he devised to show that query answering in description logics is hard in data complexity (the source's reference [Sch93]), and it starts from the failure of the ABox disjunction property, which Theorem 3.10 gives for a TBox that is not materializable (p. 16). The converse of the theorem does not hold: some materializable TBoxes have coNP-hard ELIQ-evaluation (p. 18). The page reads the theorem's hypothesis that $\mathcal T$ is not materializable as failure of ELIQ-materializability, and of ELQ-materializability for $\mathcal{ALCF}$-TBoxes, the form of Theorem 3.10 that the proof applies.

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [Materializations and materializable TBoxes](materializable-tboxes.md)
- [Query evaluation in PTime and coNP-hard query evaluation with respect to a TBox](ptime-and-conp-hard-query-evaluation.md)
- [EL and ELI instance queries](el-and-eli-instance-queries.md)

## Proof depends on

- [Materializability and the ABox disjunction property](materializability-and-the-abox-disjunction-property.md)
- [The ABox disjunction property](abox-disjunction-property.md)
- [Polynomial many-one reductions also reduce complements](../../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/compl.md)
- [Transitivity of polynomial-time many-one reductions](../../../../../TheoryOfComputation/np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/poly-many-one-red-trans.md)

## Expansion

The proof reduces 2+2-SAT, which the source defines on p. 16: the satisfiability problem for finite conjunctions of clauses with two positive and two negative literals, each literal built on a propositional variable or on one of the constants $0$ and $1$. For its NP-completeness the source cites, on the same page, an article of A. Schaerf in the *Journal of Intelligent Information Systems* 2 (1993). A good expansion links pages for 2+2-SAT and its NP-completeness, from a source that proves it.

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 3.2, pp. 16–18 (Theorem 3.11 and its proof, and the remark after it).
