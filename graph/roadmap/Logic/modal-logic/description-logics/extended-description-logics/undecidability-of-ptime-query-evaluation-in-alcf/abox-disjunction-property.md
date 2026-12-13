# The ABox disjunction property

Let $\mathcal T$ be an [$\mathcal{ALCFI}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md). For an [ABox](aboxes-under-the-standard-name-assumption.md) $\mathcal A$, individual names $a_0, \dots, a_k \in \mathsf{Ind}(\mathcal A)$ and [ELIQs](el-and-eli-instance-queries.md) $C_0(x), \dots, C_k(x)$, write $\mathcal T, \mathcal A \models C_0(a_0) \vee \dots \vee C_k(a_k)$ if every model $\mathcal I$ of $\mathcal T$ and $\mathcal A$ satisfies $\mathcal I \models C_i(a_i)$ for some $i \le k$. Then $\mathcal T$ has the *ABox disjunction property for ELIQs* (for ELQs) if, for every ABox $\mathcal A$, all $a_0, \dots, a_k \in \mathsf{Ind}(\mathcal A)$ and all ELIQs (ELQs) $C_0(x), \dots, C_k(x)$, $\mathcal T, \mathcal A \models C_0(a_0) \vee \dots \vee C_k(a_k)$ implies $\mathcal T, \mathcal A \models C_i(a_i)$ ($a_i$ is a [certain answer](certain-answers-over-a-tbox-and-an-abox.md) to $C_i(x)$) for some $i \le k$.

## Remarks

The source states: "Let $\mathcal T$ be a TBox. For an ABox $\mathcal A$, individual names $a_0, \dots, a_k \in \mathsf{Ind}(\mathcal A)$, and ELIQs $C_0(x), \dots, C_k(x)$, we write $\mathcal T, \mathcal A \models C_0(a_0) \vee \dots \vee C_k(a_k)$ if for every model $\mathcal I$ of $\mathcal T$ and $\mathcal A$, $\mathcal I \models C_i(a_i)$ holds for some $i \le k$. We say that $\mathcal T$ has the ABox disjunction property for ELIQ (resp. ELQ) if for all ABoxes $\mathcal A$, individual names $a_0, \dots, a_k \in \mathsf{Ind}(\mathcal A)$, and ELIQs (resp. ELQs) $C_0(x), \dots, C_k(x)$, $\mathcal T, \mathcal A \models C_0(a_0) \vee \dots \vee C_k(a_k)$ implies $\mathcal T, \mathcal A \models C_i(a_i)$ for some $i \le k$." (p. 16).

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [ABoxes and their models under the standard name assumption](aboxes-under-the-standard-name-assumption.md)
- [EL and ELI instance queries](el-and-eli-instance-queries.md)
- [Certain answers to a query over a TBox and an ABox](certain-answers-over-a-tbox-and-an-abox.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 3.2, p. 16 (the ABox disjunction property).
