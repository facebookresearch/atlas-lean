# TBoxes rewritable into Datalog with inequalities

Let $(\mathcal T, q(\vec x))$ be an [ontology-mediated query](ptime-and-conp-hard-query-evaluation.md). A (monadic) [$\mathrm{Datalog}^{\neq}$ program](datalog-programs-with-inequalities.md) $\Pi$ is a (monadic) *$\mathrm{Datalog}^{\neq}$-rewriting* of $(\mathcal T, q(\vec x))$ if, for every [ABox](aboxes-under-the-standard-name-assumption.md) $\mathcal A$ and every tuple $\vec a$ of individual names in $\mathsf{Ind}(\mathcal A)$ of the length of $\vec x$, $\mathcal T, \mathcal A \models q(\vec a)$ ($\vec a$ is a [certain answer](certain-answers-over-a-tbox-and-an-abox.md)) if and only if $\mathcal A \models \Pi(\vec a)$; the OMQ is then (monadic) *$\mathrm{Datalog}^{\neq}$-rewritable*, and (monadic) *Datalog-rewritable* if it has such a rewriting that uses no inequality.

For an [$\mathcal{ALCFI}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md) $\mathcal T$ and $Q$ one of the classes CQ, PEQ, ELIQ and ELQ of [conjunctive and positive existential queries](positive-existential-and-conjunctive-queries.md) and of [instance queries](el-and-eli-instance-queries.md), $\mathcal T$ is (monadic) *$\mathrm{Datalog}^{\neq}$-rewritable for $Q$* if $(\mathcal T, q(\vec x))$ is (monadic) $\mathrm{Datalog}^{\neq}$-rewritable for every $q(\vec x) \in Q$.

## Remarks

The source states: "A (monadic) Datalog program $\Pi$ is a (monadic) Datalog-rewriting of an OMQ $(\mathcal T, q(\vec x))$ if for all ABoxes $\mathcal A$ and $\vec a$ from $\mathsf{Ind}(\mathcal A)$, $\mathcal T, \mathcal A \models q(\vec a)$ iff $\mathcal A \models \Pi(\vec a)$. In this case the OMQ $(\mathcal T, q(\vec x))$ is called (monadic) Datalog-rewritable." (p. 9), "We refer to such extended programs as (monadic) $\mathrm{Datalog}^{\neq}$ programs and accordingly speak of (monadic) $\mathrm{Datalog}^{\neq}$-rewritability." (p. 9), and "Definition 2.6. Let $\mathcal T$ be an $\mathcal{ALCFI}$-TBox and let $Q \in \{\mathrm{CQ}, \mathrm{PEQ}, \mathrm{ELIQ}, \mathrm{ELQ}\}$. Then $\mathcal T$ is (monadic) $\mathrm{Datalog}^{\neq}$-rewritable for $Q$ if $(\mathcal T, q(\vec x))$ is (monadic) $\mathrm{Datalog}^{\neq}$-rewritable for every $q(\vec x) \in Q$." (p. 9).

The source's claims beyond the statement above. "$\mathrm{Datalog}^{\neq}$-programs can be evaluated in PTime [CGT89] in data complexity, and thus $\mathrm{Datalog}^{\neq}$-rewritability for $Q$ of a TBox $\mathcal T$ implies that $Q$-evaluation w.r.t. $\mathcal T$ is in PTime in data complexity." (p. 9), and "We would like to stress that the extension of Datalog to $\mathrm{Datalog}^{\neq}$ makes sense only in the presence of functional roles." (p. 9).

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
