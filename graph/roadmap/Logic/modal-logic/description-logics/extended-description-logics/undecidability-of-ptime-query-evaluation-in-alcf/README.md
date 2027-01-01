# Undecidability of PTime query evaluation for ALCF-TBoxes

For TBoxes of the description logic ALCF, whose concept inclusions are those of ALC and which may declare role names functional, it is undecidable, unless PTime = NP, whether conjunctive query evaluation with respect to a given TBox is in polynomial time in data complexity, whether it is coNP-hard, and whether the TBox is rewritable into monadic Datalog with inequalities or into Datalog with inequalities. The proof reduces a finite rectangle tiling problem. A TBox built to show that query emptiness is undecidable in ALCF derives a concept name at the corner of every tiled grid that an ABox contains; extended by one disjunction and with its auxiliary concept names hidden behind abstractions, it becomes coNP-hard and not materializable when the instance admits a tiling, and rewritable into monadic Datalog with inequalities when it does not. The source also states that materializability of such TBoxes is undecidable, without that assumption; for that point its proof relies on the materializability of the extended TBox when the instance admits no tiling, which it does not argue.

- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [ABoxes and their models under the standard name assumption](aboxes-under-the-standard-name-assumption.md)
- [Positive existential and conjunctive queries over concept and role names](positive-existential-and-conjunctive-queries.md)
- [Certain answers to a query over a TBox and an ABox](certain-answers-over-a-tbox-and-an-abox.md)
- [EL and ELI instance queries](el-and-eli-instance-queries.md)
- [Query evaluation in PTime and coNP-hard query evaluation with respect to a TBox](ptime-and-conp-hard-query-evaluation.md)
- [Datalog programs with inequalities over ABoxes](datalog-programs-with-inequalities.md)
- [TBoxes rewritable into Datalog with inequalities](datalog-rewritable-tboxes.md)
- [Materializations and materializable TBoxes](materializable-tboxes.md)
- [The ABox disjunction property](abox-disjunction-property.md)
- [Materializability and the ABox disjunction property](materializability-and-the-abox-disjunction-property.md)
- [ALCFI-TBoxes that are not ELIQ-materializable have coNP-hard ELIQ evaluation](non-materializability-implies-conp-hardness.md)
- [TBoxes that admit trivial models](tboxes-admitting-trivial-models.md)
- [Σ-extensional TBoxes](sigma-extensional-tboxes.md)
- [Abstractions and enriched abstractions of TBoxes](enriched-abstractions.md)
- [Visible facts and common materializations for enriched ALCF abstractions](visible-facts-and-materializations-for-alcf-abstractions.md)
- [Properties of enriched abstractions](properties-of-enriched-abstractions.md)
- [The finite rectangle tiling problem](finite-rectangle-tiling-problem.md)
- [The grid TBox of a finite rectangle tiling problem](grid-tbox-of-a-tiling-problem.md)
- [Grid ABoxes of a finite rectangle tiling problem](grid-aboxes.md)
- [Grid TBox properties](grid-tbox-properties/README.md)
- [The abstracted grid TBox with a disjunction is coNP-hard and not materializable if the instance admits a tiling, and monadic Datalog≠-rewritable if not](abstracted-grid-tbox-separates-tiling-instances.md)
- [For ALCF-TBoxes, PTime and coNP-hard CQ evaluation and rewritability into monadic or general Datalog with inequalities are undecidable unless PTime = NP](ptime-query-evaluation-for-alcf-is-undecidable.md)

The same source shows that, unless PTime = NP, query evaluation with respect to ALCF-TBoxes has no PTime/coNP dichotomy: for every language L in coNP there are an ALCF-TBox and a concept name M such that L reduces in polynomial time to the evaluation of the Boolean query asking for an instance of M, and the evaluation of every positive existential query reduces in polynomial time to L; the TBox simulates nondeterministic polynomial-time Turing machines on grid ABoxes. By contrast, query evaluation with respect to ALCFI-TBoxes of depth one and with respect to ALCI-TBoxes does have a PTime/coNP dichotomy, the latter through a link to the [dichotomy for finite-template constraint satisfaction problems](../../../../../TheoryOfComputation/np-completeness/satisfiability/constraint-satisfaction-problems/finite-domain-csp-dichotomy/bulatov-zhuk-csp-dichotomy-theorem.md). By a remark of the source, a modification of the construction carries both the undecidability and the non-dichotomy results over to ALCF-TBoxes of depth three.

## Sources

C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 1, pp. 2–3 (Points 1 to 4 of the results), Section 2, pp. 5–9, Section 3, pp. 10–18 (Definition 3.1 and Theorems 3.10 and 3.11), Section 6, pp. 31–35 (abstractions and Lemma 6.7), Section 7, pp. 36–43 (the finite rectangle tiling problem, Lemmas 7.1 and 7.2, Theorems 7.3 and 7.4, and depth three).
- [Decoding concepts from a Σ-abstraction](decoding-concepts-from-a-sigma-abstraction.md)
- [A hom-initial model for the auxiliary TBox of an enriched abstraction](hom-initial-model-for-the-auxiliary-tbox.md)
