# ALCFI-TBoxes that are not ELIQ-materializable have coNP-hard ELIQ evaluation

If an [$\mathcal{ALCFI}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md) $\mathcal T$ is not ELIQ-[materializable](materializable-tboxes.md), then [ELIQ-evaluation w.r.t. $\mathcal T$ is coNP-hard](ptime-and-conp-hard-query-evaluation.md). If an $\mathcal{ALCF}$-TBox $\mathcal T$ is not ELQ-materializable, then ELQ-evaluation w.r.t. $\mathcal T$ is coNP-hard.

## Remarks

The source's claims beyond the statement above. The proof reduces from [2+2-SAT](../../../../../TheoryOfComputation/np-completeness/satisfiability/2-2-sat/two-plus-two-sat.md), a restricted form of propositional satisfiability attributed by the source to Schaerf [Sch93] (not read; unverified) as a tool for establishing data-complexity lower bounds in description logics, and it starts from the failure of the ABox disjunction property given by Theorem 3.10 for a non-materializable TBox (p. 16). The converse of the theorem fails: there exist materializable TBoxes whose ELIQ-evaluation is coNP-hard, and for such TBoxes materializations exist but cannot always be computed in polynomial time unless $\mathrm{PTime} = \mathrm{coNP}$ (p. 18). The theorem states its hypothesis as $\mathcal T$ not being materializable, which the page states as failure of ELIQ-materializability, and of ELQ-materializability for $\mathcal{ALCF}$-TBoxes, matching the form of Theorem 3.10 applied in the proof (p. 16).

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [Materializations and materializable TBoxes](materializable-tboxes.md)
- [Query evaluation in PTime and coNP-hard query evaluation with respect to a TBox](ptime-and-conp-hard-query-evaluation.md)
- [EL and ELI instance queries](el-and-eli-instance-queries.md)

## Proof depends on

- [Materializability and the ABox disjunction property](materializability-and-the-abox-disjunction-property.md)
- [The ABox disjunction property](abox-disjunction-property.md)
- [ABoxes and their models under the standard name assumption](aboxes-under-the-standard-name-assumption.md)
- [Certain answers to a query over a TBox and an ABox](certain-answers-over-a-tbox-and-an-abox.md)
- [The 2+2-SAT problem](../../../../../TheoryOfComputation/np-completeness/satisfiability/2-2-sat/two-plus-two-sat.md)
- [2+2-SAT is NP-complete](../../../../../TheoryOfComputation/np-completeness/satisfiability/2-2-sat/two-plus-two-sat-is-np-complete.md)
- [NP-complete decision problems](../../../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md)
- [The class coNP](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)
- [The complexity class NP](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial-time many-one reduction](../../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
- [Polynomial many-one reductions also reduce complements](../../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/compl.md)
- [Transitivity of polynomial-time many-one reductions](../../../../../TheoryOfComputation/np-completeness/satisfiability/3-satisfiability/poly-many-one-red-trans.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 3.2, pp. 16–18 (Theorem 3.11 and its proof, and the remark after it).
