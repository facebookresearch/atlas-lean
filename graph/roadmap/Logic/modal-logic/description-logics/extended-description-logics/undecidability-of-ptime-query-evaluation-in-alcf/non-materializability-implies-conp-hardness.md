# ALCFI-TBoxes that are not ELIQ-materializable have coNP-hard ELIQ evaluation

If an [$\mathcal{ALCFI}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md) $\mathcal T$ is not ELIQ-[materializable](materializable-tboxes.md), then [ELIQ-evaluation w.r.t. $\mathcal T$ is coNP-hard](ptime-and-conp-hard-query-evaluation.md). If an $\mathcal{ALCF}$-TBox $\mathcal T$ is not ELQ-materializable, then ELQ-evaluation w.r.t. $\mathcal T$ is coNP-hard.

## Remarks

The source's claims beyond the statement above. The proof reduces from the complement of [2+2-SAT](../../../../../TheoryOfComputation/np-completeness/satisfiability/2-2-sat/two-plus-two-sat.md) (2+2-UNSAT), constructing from a 2+2 formula $\varphi$ an ABox $\mathcal{A}_\varphi$ with a distinguished individual $f$ such that $\varphi$ is unsatisfiable if and only if $\mathcal{T}, \mathcal{A}_\varphi \models q(f)$ for a fixed query $q(x)$ (pp. 16–18); the source attributes 2+2-SAT to Schaerf [Sch93] (not read; unverified) as a tool for establishing data-complexity lower bounds in description logics, and starts from the failure of the ABox disjunction property given by Theorem 3.10 for a non-materializable TBox (p. 16). The theorem gives a coNP-hardness lower bound rather than completeness, and its converse fails: there exist materializable TBoxes whose ELIQ-evaluation is coNP-hard, and for such TBoxes materializations exist but cannot always be computed in polynomial time unless $\mathrm{PTime} = \mathrm{coNP}$ (p. 18). The theorem states its hypothesis as $\mathcal T$ not being materializable, which the page states as failure of ELIQ-materializability, and of ELQ-materializability for $\mathcal{ALCF}$-TBoxes, matching the form of Theorem 3.10 applied in the proof (p. 16).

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
- [NP-complete decision problems](../../../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md)
- [The class coNP](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)
- [The complexity class NP](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial-time many-one reduction](../../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
- [Polynomial many-one reductions also reduce complements](../../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/compl.md)
- [Transitivity of polynomial-time many-one reductions](../../../../../TheoryOfComputation/np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/poly-many-one-red-trans.md)

## Expansion

The proof reduces from the complement of [2+2-SAT](../../../../../TheoryOfComputation/np-completeness/satisfiability/2-2-sat/two-plus-two-sat.md) (2+2-UNSAT) and relies on the NP-completeness of 2+2-SAT, for which Lutz and Wolter (2017, Section 3.2, p. 16) cite A. Schaerf (*Journal of Intelligent Information Systems* 2(3), pp. 265–278, 1993, doi:10.1007/BF00962071 (not read; unverified)). A good expansion adds a settled planned page for the NP-completeness of 2+2-SAT from a read settling source establishing both NP membership and the full polynomial-time reduction for the stated input convention, and links it under `## Proof depends on`.

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 3.2, pp. 16–18 (Theorem 3.11 and its proof, and the remark after it).
- A. Schaerf, "On the complexity of the instance checking problem in concept languages with existential quantification", *Journal of Intelligent Information Systems* 2(3), pp. 265–278, 1993, doi:10.1007/BF00962071 (not read; unverified), credited in Lutz and Wolter (2017), p. 16, for 2+2-SAT and its NP-completeness.
