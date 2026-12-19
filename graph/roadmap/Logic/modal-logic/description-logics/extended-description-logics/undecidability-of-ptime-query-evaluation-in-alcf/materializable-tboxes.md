# Materializations and materializable TBoxes

Let $\mathcal T$ be an [$\mathcal{ALCFI}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md) and $Q$ one of the classes CQ, PEQ, ELIQ and ELQ of [conjunctive and positive existential queries](positive-existential-and-conjunctive-queries.md) and of [instance queries](el-and-eli-instance-queries.md).

1. A model $\mathcal I$ of $\mathcal T$ and an [ABox](aboxes-under-the-standard-name-assumption.md) $\mathcal A$, finite or infinite, is a $Q$-*materialization* of $\mathcal T$ and $\mathcal A$ if, for every query $q(\vec x) \in Q$ and every tuple $\vec a$ of individual names in $\mathsf{Ind}(\mathcal A)$ of the length of $\vec x$, $\mathcal I \models q(\vec a)$ if and only if $\mathcal T, \mathcal A \models q(\vec a)$ ($\vec a$ is a [certain answer](certain-answers-over-a-tbox-and-an-abox.md)).
2. $\mathcal T$ is $Q$-*materializable* if a $Q$-materialization of $\mathcal T$ and $\mathcal A$ exists for each ABox $\mathcal A$ that is consistent w.r.t. $\mathcal T$.

A *materialization* is a PEQ-materialization, and $\mathcal T$ is *materializable* if it is PEQ-materializable.

## Remarks

The source's claims beyond the statement above. Each PEQ-materialization is a CQ-materialization, each CQ-materialization an ELIQ-materialization, and each ELIQ-materialization an ELQ-materialization, which the source calls trivial (p. 11). As an application of its Theorem 3.7, the source shows in Theorem 3.9 that PEQ-, CQ- and ELIQ-materializability coincide, and that for $\mathcal{ALCF}$-TBoxes they also coincide with ELQ-materializability; it therefore sometimes omits the query language and writes materialization for PEQ-materialization (p. 15), which is how the page reads materializability without a query language.

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [ABoxes and their models under the standard name assumption](aboxes-under-the-standard-name-assumption.md)
- [Positive existential and conjunctive queries over concept and role names](positive-existential-and-conjunctive-queries.md)
- [EL and ELI instance queries](el-and-eli-instance-queries.md)
- [Certain answers to a query over a TBox and an ABox](certain-answers-over-a-tbox-and-an-abox.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 3, pp. 10–11 (Definition 3.1), and p. 15 (Theorem 3.9 and the convention after it).
