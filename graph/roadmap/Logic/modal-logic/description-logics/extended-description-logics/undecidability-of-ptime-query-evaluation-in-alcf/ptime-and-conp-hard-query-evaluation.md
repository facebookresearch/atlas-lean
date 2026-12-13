# Query evaluation in PTime and coNP-hard query evaluation with respect to a TBox

An *ontology-mediated query* (OMQ) is a pair $(\mathcal T, q(\vec x))$ of an [$\mathcal{ALCFI}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md) $\mathcal T$ and a [positive existential query](positive-existential-and-conjunctive-queries.md) $q(\vec x)$. Its *query evaluation problem* is to decide, given an [ABox](aboxes-under-the-standard-name-assumption.md) $\mathcal A$ and a tuple $\vec a$ of individual names in $\mathsf{Ind}(\mathcal A)$ of the length of $\vec x$, whether $\vec a$ is a [certain answer](certain-answers-over-a-tbox-and-an-abox.md), $\mathcal T, \mathcal A \models q(\vec a)$.

Let $\mathcal T$ be an $\mathcal{ALCFI}$-TBox and $Q$ one of the classes CQ, PEQ, ELIQ and ELQ of [conjunctive queries](positive-existential-and-conjunctive-queries.md), positive existential queries and [instance queries](el-and-eli-instance-queries.md). Then:

- $Q$-*evaluation w.r.t.* $\mathcal T$ *is in PTime* if, for every $q(\vec x) \in Q$, the query evaluation problem for $(\mathcal T, q(\vec x))$ is in [P](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md);
- $Q$-*evaluation w.r.t.* $\mathcal T$ *is coNP-hard* if, for some $q(\vec x) \in Q$, the query evaluation problem for $(\mathcal T, q(\vec x))$ is coNP-hard: every decision problem in [coNP](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md) reduces to it by a [polynomial-time many-one reduction](../../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md).

The page assumes that the concept, role and individual names are $A_1, A_2, \dots$, $r_1, r_2, \dots$ and $a_1, a_2, \dots$, and that the query evaluation problem for $(\mathcal T, q(\vec x))$ is the [decision problem](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md) that accepts exactly the bitstrings coding a pair $(\mathcal A, \vec a)$ with $\mathcal T, \mathcal A \models q(\vec a)$, for a fixed coding that lists the assertions of $\mathcal A$ and the entries of $\vec a$ with the indices of their names written in binary.

## Remarks

The source states: "An ontology-mediated query (OMQ) is a pair $(\mathcal T, q(\vec x))$ with $\mathcal T$ a TBox $\mathcal T$ and $q(\vec x)$ a query. The query evaluation problem for $(\mathcal T, q(\vec x))$ is to decide, given an ABox $\mathcal A$ and $\vec a$ in $\mathsf{Ind}(\mathcal A)$, whether $\mathcal T, \mathcal A \models q(\vec a)$." (p. 8), and "Definition 2.3. Let $\mathcal T$ be an $\mathcal{ALCFI}$-TBox and let $Q \in \{\mathrm{CQ}, \mathrm{PEQ}, \mathrm{ELIQ}, \mathrm{ELQ}\}$. Then • $Q$-evaluation w.r.t. $\mathcal T$ is in PTime if for every $q(\vec x) \in Q$, the query evaluation problem for $(\mathcal T, q(\vec x))$ is in PTime. • $Q$-evaluation w.r.t. $\mathcal T$ is coNP-hard if there exists $q(\vec x) \in Q$ such that the query evaluation problem for $(\mathcal T, q(\vec x))$ is coNP-hard." (p. 8). It notes: "When speaking of complexity, we always mean data complexity" (footnote 1, p. 1). The page reads the TBox of an OMQ as an $\mathcal{ALCFI}$-TBox and its query as a PEQ, the languages of Definition 2.3. It fixes no coding of ABoxes and tuples; the page adds the coding above.

The source's claims beyond the statement above. "Note that one should not think of '$Q$-evaluation w.r.t. $\mathcal T$' as a decision problem since, informally, this is a collection of infinitely many decision problems, one for each query in $Q$. Instead, one should think of '$Q$-evaluation w.r.t. $\mathcal T$ to be in PTime' (or coNP-hard) as a property of $\mathcal T$." (p. 8).

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [ABoxes and their models under the standard name assumption](aboxes-under-the-standard-name-assumption.md)
- [Positive existential and conjunctive queries over concept and role names](positive-existential-and-conjunctive-queries.md)
- [EL and ELI instance queries](el-and-eli-instance-queries.md)
- [Certain answers to a query over a TBox and an ABox](certain-answers-over-a-tbox-and-an-abox.md)
- [Decision problems](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md)
- [The complexity class P](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The class coNP](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)
- [Polynomial-time many-one reduction](../../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 1, footnote 1, p. 1 (data complexity), and Section 2, p. 8 (ontology-mediated queries, the query evaluation problem and Definition 2.3).
