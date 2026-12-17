# For ALCF-TBoxes, PTime and coNP-hard CQ evaluation and rewritability into monadic or general Datalog with inequalities are undecidable unless PTime = NP

Each of the following properties of [$\mathcal{ALCF}$-TBoxes](tboxes-of-alc-alci-alcf-and-alcfi.md) $\mathcal T$ is undecidable under the assumption that $\mathrm{P} \neq \mathrm{NP}$ (the classes [P](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md) and [NP](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)): the predicate on $\mathcal{ALCF}$-TBoxes that holds exactly for the TBoxes with the property is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

1. $\mathcal T$ has [CQ-evaluation in PTime](ptime-and-conp-hard-query-evaluation.md).
2. $\mathcal T$ has coNP-hard CQ-evaluation.
3. For CQ, $\mathcal T$ is monadic [$\mathrm{Datalog}^{\neq}$-rewritable](datalog-rewritable-tboxes.md).
4. For CQ, $\mathcal T$ is $\mathrm{Datalog}^{\neq}$-rewritable.

The source states, as Point (5) of the theorem and without the assumption $\mathrm{P} \neq \mathrm{NP}$, that it is undecidable in the same sense whether $\mathcal T$ is [materializable](materializable-tboxes.md), that is, PEQ-materializable (Theorem 7.3, p. 40). The source's proof of the theorem, an appeal to Lemma 7.2 (p. 40), rests for this point on the claim that the TBox of Lemma 7.2 is materializable when the instance admits no tiling, for which the printed proof of that lemma gives no argument (pp. 39–40). That proof also applies Lemma 6.7, which the source states and proves only for $\mathcal{ALCI}$-TBoxes (p. 34), to an $\mathcal{ALCF}$-TBox (pp. 39–40).

The page assumes that $\mathcal{ALCF}$-TBoxes, over the concept names $A_1, A_2, \dots$ and the role names $r_1, r_2, \dots$, are coded by natural numbers through a coding computable in both directions: the code of a TBox is computable from the TBox, and from a number one can compute whether it codes a TBox and, if it does, the TBox.

## Remarks

The source's claims beyond the statement above. Its approach reduces an undecidable rectangle tiling problem, using the concept names hidden by abstraction from its Section 6 (p. 37). The TBoxes built in the undecidability proof and in the non-dichotomy proof have depth four; by a remark of the source, a modification of the construction lowers their depth to three, so that both results apply to $\mathcal{ALCF}$-TBoxes of depth three as well (p. 43). It defines neither a coding of TBoxes nor undecidability, and names no query language in Points (3) and (4); the page adds the coding and the reading of undecidability above, reads Points (3) and (4) for CQ, the language of Points (1) and (2) and of Lemma 7.2, and reads Point (5) as PEQ-materializability, the convention the source adopts after its Theorem 3.9 (p. 15).

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [Query evaluation in PTime and coNP-hard query evaluation with respect to a TBox](ptime-and-conp-hard-query-evaluation.md)
- [TBoxes rewritable into Datalog with inequalities](datalog-rewritable-tboxes.md)
- [Materializations and materializable TBoxes](materializable-tboxes.md)
- [The complexity class P](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The complexity class NP](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The abstracted grid TBox with a disjunction is coNP-hard and not materializable if the instance admits a tiling, and monadic Datalog≠-rewritable if not](abstracted-grid-tbox-separates-tiling-instances.md)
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

## Expansion

The proof reduces the [finite rectangle tiling problem](finite-rectangle-tiling-problem.md) through Lemma 7.2 and needs that this problem is undecidable, which the source asserts without proof or citation (p. 37), as does the paper of Baader, Bienvenu, Lutz and Wolter from which the grid TBox comes (Section 4, p. 19). The problems of [The tiling problem is undecidable](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md) and [The finite tiling problem is undecidable](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-finite-tiling-problem-is-undecidable.md) are other problems. For Points (1) to (4) the proof also needs that $\mathrm{Datalog}^{\neq}$ programs are evaluated in polynomial time in data complexity, which the source credits to Ceri, Gottlob and Tanca (p. 9); [Datalog evaluation is PTIME-complete in data complexity](../../../../../ComputerScience/databases/datalog/datalog-evaluation-is-ptime-complete-in-data-complexity.md) covers programs without inequalities. Point (5) needs, in addition, an argument for the materializability claim of Lemma 7.2 (2). A good expansion links a page for the undecidability of the finite rectangle tiling problem, from a source that proves it, a page for the polynomial-time evaluation of $\mathrm{Datalog}^{\neq}$ programs, and, for Point (5), a page that proves the materializability claim of Lemma 7.2 (2).

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 1, p. 3 (Point 4 of the results), Section 2, p. 9 (the evaluation of $\mathrm{Datalog}^{\neq}$ programs), Section 3, p. 15 (the convention on materializability), Section 6, p. 34 (Lemma 6.7), and Section 7, p. 37 (the approach and the undecidability of the tiling problem), pp. 39–40 (Lemma 7.2 and its proof), p. 40 (Theorem 7.3) and p. 43 (depth three).
- F. Baader, M. Bienvenu, C. Lutz and F. Wolter, "Query and predicate emptiness in ontology-based data access", *Journal of Artificial Intelligence Research* 56, pp. 1–59, 2016, doi:10.1613/jair.4866: Section 4, p. 19, which also states the undecidability of the tiling problem without proof or citation.
