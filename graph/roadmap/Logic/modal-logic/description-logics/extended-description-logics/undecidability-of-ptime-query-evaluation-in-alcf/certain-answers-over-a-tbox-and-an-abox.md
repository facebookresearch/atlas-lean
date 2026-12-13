# Certain answers to a query over a TBox and an ABox

Let $\mathcal T$ be an [$\mathcal{ALCFI}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md), $\mathcal A$ an [ABox](aboxes-under-the-standard-name-assumption.md) and $q(\vec x)$ a [positive existential query](positive-existential-and-conjunctive-queries.md) with answer variables $\vec x = x_1, \dots, x_n$. A tuple $\vec a = a_1, \dots, a_n$ of individual names in $\mathsf{Ind}(\mathcal A)$ is a *certain answer* to $q(\vec x)$ in $\mathcal A$ w.r.t. $\mathcal T$, written $\mathcal T, \mathcal A \models q(\vec a)$, if $\mathcal I \models q(\vec a)$ for every model $\mathcal I$ of $\mathcal T$ and $\mathcal A$. If $\mathcal A$ is not consistent w.r.t. $\mathcal T$, every tuple of $n$ individual names in $\mathsf{Ind}(\mathcal A)$ is a certain answer.

## Remarks

The source states: "A tuple $\vec a \in \mathsf{Ind}(\mathcal A)$, $\mathcal A$ an ABox, is a certain answer to $q(\vec x)$ in $\mathcal A$ w.r.t. a TBox $\mathcal T$, in symbols $\mathcal T, \mathcal A \models q(\vec a)$, if $\mathcal I \models q(\vec a)$ for all models $\mathcal I$ of $\mathcal T$ and $\mathcal A$." (pp. 6–7).

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [ABoxes and their models under the standard name assumption](aboxes-under-the-standard-name-assumption.md)
- [Positive existential and conjunctive queries over concept and role names](positive-existential-and-conjunctive-queries.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 2, pp. 6–7 (certain answers).
