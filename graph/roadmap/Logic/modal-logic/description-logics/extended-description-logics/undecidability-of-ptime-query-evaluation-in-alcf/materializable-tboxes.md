# Materializations and materializable TBoxes

Let $\mathcal T$ be an [$\mathcal{ALCFI}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md) and $Q$ one of the classes CQ, PEQ, ELIQ and ELQ of [conjunctive and positive existential queries](positive-existential-and-conjunctive-queries.md) and of [instance queries](el-and-eli-instance-queries.md).

1. A model $\mathcal I$ of $\mathcal T$ and an [ABox](aboxes-under-the-standard-name-assumption.md) $\mathcal A$, finite or infinite, is a $Q$-*materialization* of $\mathcal T$ and $\mathcal A$ if, for every query $q(\vec x) \in Q$ and every tuple $\vec a$ of individual names in $\mathsf{Ind}(\mathcal A)$ of the length of $\vec x$, $\mathcal I \models q(\vec a)$ if and only if $\mathcal T, \mathcal A \models q(\vec a)$ ($\vec a$ is a [certain answer](certain-answers-over-a-tbox-and-an-abox.md)).
2. $\mathcal T$ is $Q$-*materializable* if, for every ABox $\mathcal A$ that is consistent w.r.t. $\mathcal T$, there is a $Q$-materialization of $\mathcal T$ and $\mathcal A$.

A *materialization* is a PEQ-materialization, and $\mathcal T$ is *materializable* if it is PEQ-materializable.

## Remarks

The source states: "Definition 3.1. Let $\mathcal T$ be an $\mathcal{ALCFI}$-TBox and $Q \in \{\mathrm{CQ}, \mathrm{PEQ}, \mathrm{ELIQ}, \mathrm{ELQ}\}$. Then (1) a model $\mathcal I$ of $\mathcal T$ and an ABox $\mathcal A$ is a $Q$-materialization of $\mathcal T$ and $\mathcal A$ if for all queries $q(\vec x) \in Q$ and $\vec a \subseteq \mathsf{Ind}(\mathcal A)$, we have $\mathcal I \models q(\vec a)$ iff $\mathcal T, \mathcal A \models q(\vec a)$; (2) $\mathcal T$ is $Q$-materializable if for every ABox $\mathcal A$ that is consistent w.r.t. $\mathcal T$, there exists a $Q$-materialization of $\mathcal T$ and $\mathcal A$." (p. 10), after describing a materialization as "a (potentially infinite) model of $\mathcal T$ and $\mathcal A$ that gives the same answers to queries in $Q$ as $\mathcal T$ and $\mathcal A$ do" (p. 10). It continues: "Because of Theorem 3.9, we sometimes speak of materializability without reference to a query language and of materializations instead of PEQ-materializations." (p. 15). The page reads materializability without a query language as PEQ-materializability.

The source's claims beyond the statement above. "Trivially, every PEQ-materialization is a CQ-materialization, every CQ-materialization is an ELIQ-materialization and every ELIQ-materialization is an ELQ-materialization." (p. 11), and "As an application of Theorem 3.7, we now show that materializability coincides for the query languages PEQ, CQ, and ELIQ (and that for $\mathcal{ALCF}$-TBoxes, all these also coincide with ELQ-materializability)." (p. 15).

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [ABoxes and their models under the standard name assumption](aboxes-under-the-standard-name-assumption.md)
- [Positive existential and conjunctive queries over concept and role names](positive-existential-and-conjunctive-queries.md)
- [EL and ELI instance queries](el-and-eli-instance-queries.md)
- [Certain answers to a query over a TBox and an ABox](certain-answers-over-a-tbox-and-an-abox.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 3, pp. 10–11 (Definition 3.1), and p. 15 (Theorem 3.9 and the convention after it).
