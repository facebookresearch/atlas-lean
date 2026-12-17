# TBoxes rewritable into Datalog with inequalities

Let $(\mathcal T, q(\vec x))$ be an [ontology-mediated query](ptime-and-conp-hard-query-evaluation.md). A (monadic) [$\mathrm{Datalog}^{\neq}$ program](datalog-programs-with-inequalities.md) $\Pi$ is a (monadic) *$\mathrm{Datalog}^{\neq}$-rewriting* of $(\mathcal T, q(\vec x))$ if, for every [ABox](aboxes-under-the-standard-name-assumption.md) $\mathcal A$ and every tuple $\vec a$ of individual names in $\mathsf{Ind}(\mathcal A)$ of the length of $\vec x$, $\mathcal T, \mathcal A \models q(\vec a)$ ($\vec a$ is a [certain answer](certain-answers-over-a-tbox-and-an-abox.md)) if and only if $\mathcal A \models \Pi(\vec a)$; the OMQ is then (monadic) *$\mathrm{Datalog}^{\neq}$-rewritable*, and (monadic) *Datalog-rewritable* if it has such a rewriting that uses no inequality.

For an [$\mathcal{ALCFI}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md) $\mathcal T$ and $Q$ one of the classes CQ, PEQ, ELIQ and ELQ of [conjunctive and positive existential queries](positive-existential-and-conjunctive-queries.md) and of [instance queries](el-and-eli-instance-queries.md), $\mathcal T$ is (monadic) *$\mathrm{Datalog}^{\neq}$-rewritable for $Q$* if $(\mathcal T, q(\vec x))$ is (monadic) $\mathrm{Datalog}^{\neq}$-rewritable for every $q(\vec x) \in Q$.

## Remarks

The source's claims beyond the statement above. Since $\mathrm{Datalog}^{\neq}$ programs are evaluable in polynomial time in data complexity, for which the source cites its reference [CGT89], a TBox $\mathcal T$ that is $\mathrm{Datalog}^{\neq}$-rewritable for $Q$ has $Q$-evaluation in PTime (p. 9). The source also stresses that extending Datalog by inequalities is meaningful only for logics with functional roles (p. 9).

## Depends on

- [Datalog programs with inequalities over ABoxes](datalog-programs-with-inequalities.md)
- [Query evaluation in PTime and coNP-hard query evaluation with respect to a TBox](ptime-and-conp-hard-query-evaluation.md)
- [Certain answers to a query over a TBox and an ABox](certain-answers-over-a-tbox-and-an-abox.md)
- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [ABoxes and their models under the standard name assumption](aboxes-under-the-standard-name-assumption.md)
- [Positive existential and conjunctive queries over concept and role names](positive-existential-and-conjunctive-queries.md)
- [EL and ELI instance queries](el-and-eli-instance-queries.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 2, p. 9 (Datalog rewritings and Definition 2.6).
