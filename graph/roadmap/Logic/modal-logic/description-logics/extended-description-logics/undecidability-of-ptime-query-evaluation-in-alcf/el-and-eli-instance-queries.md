# EL and ELI instance queries

The $\mathcal{EL}$-*concepts* are formed by the rule $C, D ::= \top \mid A \mid C \sqcap D \mid \exists r.C$ with $A \in \mathsf{N_C}$ and $r \in \mathsf{N_R}$: the [EL concepts](../../query-inseparability-for-alc-ontologies/el-concepts-and-tboxes.md). The $\mathcal{ELI}$-*concepts* are formed by the same rule with $r$ a role name or an [inverse role](tboxes-of-alc-alci-alcf-and-alcfi.md) $r^-$. For an $\mathcal{ELI}$-concept $C$ and a variable $x$, $C(x)$ is an $\mathcal{ELI}$ *query* (ELIQ), and an $\mathcal{EL}$ *query* (ELQ) if $C$ is an $\mathcal{EL}$-concept.

An ELIQ $C(x)$ is identified with an acyclic [conjunctive query](positive-existential-and-conjunctive-queries.md) whose only answer variable is $x$. The page assumes the translation $C(x) = \exists \vec y\, \tau_x(C)$, where $\vec y$ lists the variables of $\tau_x(C)$ other than $x$ and $\tau_x(\top)$ is the empty conjunction, $\tau_x(A) = A(x)$, $\tau_x(C \sqcap D) = \tau_x(C) \wedge \tau_x(D)$, $\tau_x(\exists r.C) = r(x, y) \wedge \tau_y(C)$ and $\tau_x(\exists r^-.C) = r(y, x) \wedge \tau_y(C)$, with $y$ a new variable each time. For example, $\exists r.(A \sqcap \exists s^-.B)(x)$ is $\exists y_1 \exists y_2\, (r(x, y_1) \wedge A(y_1) \wedge s(y_2, y_1) \wedge B(y_2))$.

## Remarks

The source states: "$\mathcal{EL}$-concepts are constructed from $\mathsf{N_C}$ and $\mathsf{N_R}$ according to the syntax rule $C, D := \top \mid A \mid C \sqcap D \mid \exists r.C$ and $\mathcal{ELI}$-concepts additionally admit inverse roles." (p. 7), "If $C$ is an $\mathcal{ELI}$-concept and $x$ a variable, then $C(x)$ is called an $\mathcal{ELI}$ query (ELIQ); if $C$ is an $\mathcal{EL}$-concept, then $C(x)$ is called an $\mathcal{EL}$ query (ELQ). Note that every ELIQ can be regarded as an acyclic CQ with one answer variable, and indeed this is an equivalent definition of ELIQs" (p. 7), the example "the ELIQ $\exists r.(A \sqcap \exists s^-.B)(x)$ is equivalent to the acyclic CQ $\exists y_1 \exists y_2 (r(x, y_1) \wedge A(y_1) \wedge s(y_2, y_1) \wedge B(y_2))$." (p. 7), and "In what follows, we will not distinguish between an ELIQ and its translation into an acyclic CQ with one answer variable and freely apply notions introduced for PEQs also to ELIQs and ELQs." (p. 7). It does not spell out the translation; the page adds the one above.

## Depends on

- [EL concepts and TBoxes](../../query-inseparability-for-alc-ontologies/el-concepts-and-tboxes.md)
- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [Positive existential and conjunctive queries over concept and role names](positive-existential-and-conjunctive-queries.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 2, p. 7 ($\mathcal{EL}$- and $\mathcal{ELI}$-concepts, ELQs and ELIQs).
