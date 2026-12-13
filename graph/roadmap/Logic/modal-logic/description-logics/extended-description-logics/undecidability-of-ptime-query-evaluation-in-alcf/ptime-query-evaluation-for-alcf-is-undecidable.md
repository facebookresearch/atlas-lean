# For ALCF-TBoxes, PTime and coNP-hard CQ evaluation and rewritability into monadic or general Datalog with inequalities are undecidable unless PTime = NP, and materializability is undecidable

Each of the following properties of [$\mathcal{ALCF}$-TBoxes](tboxes-of-alc-alci-alcf-and-alcfi.md) $\mathcal T$ is undecidable, the first four under the assumption that $\mathrm{P} \neq \mathrm{NP}$ (the classes [P](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md) and [NP](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)): the predicate on $\mathcal{ALCF}$-TBoxes that holds exactly for the TBoxes with the property is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

1. [CQ-evaluation w.r.t. $\mathcal T$ is in PTime](ptime-and-conp-hard-query-evaluation.md).
2. CQ-evaluation w.r.t. $\mathcal T$ is coNP-hard.
3. $\mathcal T$ is monadic [$\mathrm{Datalog}^{\neq}$-rewritable](datalog-rewritable-tboxes.md) for CQ.
4. $\mathcal T$ is $\mathrm{Datalog}^{\neq}$-rewritable for CQ.
5. $\mathcal T$ is [materializable](materializable-tboxes.md), that is, PEQ-materializable.

The page assumes that $\mathcal{ALCF}$-TBoxes, over the concept names $A_1, A_2, \dots$ and the role names $r_1, r_2, \dots$, are coded by natural numbers through a coding computable in both directions: the code of a TBox is computable from the TBox, and from a number one can compute whether it codes a TBox and, if it does, the TBox.

## Remarks

The source states: "Lemma 7.2 implies the announced undecidability results." and "Theorem 7.3. For $\mathcal{ALCF}$-TBoxes $\mathcal T$, the following problems are undecidable (Points 1 to 4 are subject to the side condition that PTime $\neq$ NP): (1) CQ-evaluation w.r.t. $\mathcal T$ is in PTime; (2) CQ-evaluation w.r.t. $\mathcal T$ is coNP-hard; (3) $\mathcal T$ is monadic $\mathrm{Datalog}^{\neq}$-rewritable; (4) $\mathcal T$ is $\mathrm{Datalog}^{\neq}$-rewritable; (5) $\mathcal T$ is materializable." (p. 40). Its proof is by "reduction of an undecidable rectangle tiling problem" that reuses "the 'hidden concepts' introduced in the previous section" (p. 37). It defines neither a coding of TBoxes nor undecidability, and names no query language in Points (3) and (4); the page adds the coding and the reading of undecidability above, and reads Points (3) and (4) for CQ, the language of Points (1) and (2) and of Lemma 7.2, and Point (5) as PEQ-materializability, following "Because of Theorem 3.9, we sometimes speak of materializability without reference to a query language and of materializations instead of PEQ-materializations." (p. 15).

The source's claims beyond the statement above. "Observe that the TBoxes constructed in the undecidability and the non-dichotomy proof are both of depth four. This can be easily reduced to depth three" (p. 43), and "Thus, our undecidability and non-dichotomy results hold for $\mathcal{ALCF}$-TBoxes of depth three already." (p. 43).

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [Query evaluation in PTime and coNP-hard query evaluation with respect to a TBox](ptime-and-conp-hard-query-evaluation.md)
- [TBoxes rewritable into Datalog with inequalities](datalog-rewritable-tboxes.md)
- [Materializations and materializable TBoxes](materializable-tboxes.md)
- [The complexity class P](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The complexity class NP](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The abstracted grid TBox with a disjunction is coNP-hard and not materializable if the instance admits a tiling, and monadic Datalog≠-rewritable and materializable if not](abstracted-grid-tbox-separates-tiling-instances.md)
- [The finite rectangle tiling problem](finite-rectangle-tiling-problem.md)
- [The grid TBox of a finite rectangle tiling problem](grid-tbox-of-a-tiling-problem.md)
- [Abstractions and enriched abstractions of TBoxes](enriched-abstractions.md)
- [The class coNP](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)
- [Polynomial time is closed under complement](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/boolean-closure-of-canonical-p/compl-mem-p.md)
- [Polynomial many-one reductions also reduce complements](../../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/compl.md)
- [An NP-hard problem in P puts all of NP in P](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/consequences-of-canonical-polynomial-time-reduct/np-subset-p.md)
- [Decidability by multi-stack machines is closed under complement](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 1, p. 3 (Point 4 of the results), Section 7, p. 37 (the approach) and p. 40 (Theorem 7.3), and p. 43 (depth three).
