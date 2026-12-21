# Positive existential and conjunctive queries over concept and role names

A *positive existential query* (PEQ) $q(\vec x)$, with free variables $\vec x = x_1, \dots, x_n$, is a first-order formula built from atoms $A(x)$ and $r(x, y)$, with $A \in \mathsf{N_C}$, $r \in \mathsf{N_R}$ and variables $x, y$, by conjunction, disjunction and existential quantification. The variables $\vec x$ are its *answer variables*, and $q$ is *Boolean* if $n = 0$. An *assignment* for $q(\vec x)$ in an [interpretation](tboxes-of-alc-alci-alcf-and-alcfi.md) $\mathcal I$ sends each variable occurring in $q(\vec x)$ to an element of $\Delta^{\mathcal I}$. A tuple $\vec a = a_1, \dots, a_n$ of individual names in $\Delta^{\mathcal I}$ is an *answer* to $q(\vec x)$ in $\mathcal I$, written $\mathcal I \models q(\vec a)$, if some assignment $\pi$ for $q(\vec x)$ with $\pi(x_i) = a_i$ for $1 \le i \le n$ satisfies $q(\vec x)$ in $\mathcal I$ in the sense of first-order logic, each concept name read as the unary relation $A^{\mathcal I}$ and each role name as the binary relation $r^{\mathcal I}$.

A PEQ that uses no disjunction is a *conjunctive query* (CQ), written $\exists \vec y\, \varphi(\vec x, \vec y)$ with $\varphi(\vec x, \vec y)$ a conjunction of atoms $A(x)$ and $r(x, y)$: a [conjunctive query](../../query-inseparability-for-alc-ontologies/conjunctive-queries-and-certain-answers.md) over concept and role names.

## Remarks

The source's claims beyond the statement above. Every PEQ $q(\vec x)$ can be written equivalently as a disjunction $\bigvee_{i \in I} q_i(\vec x)$ of CQs $q_i(\vec x)$, a union of conjunctive queries (UCQ), which the source calls easy to see (p. 7). The source writes $\mathsf{Ind}(\mathcal I)$ for the range of answer tuples, which the page reads as the individual names in $\Delta^{\mathcal I}$.

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [Conjunctive queries and certain answers over knowledge bases](../../query-inseparability-for-alc-ontologies/conjunctive-queries-and-certain-answers.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 2, pp. 6–7 (positive existential queries, answers in an interpretation, and conjunctive queries).
