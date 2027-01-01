# ABox unraveling and unraveling-tolerant TBoxes

Dropping the finiteness requirement on [ABoxes](../aboxes-under-the-standard-name-assumption.md) yields *infinite ABoxes*, nonempty sets of concept assertions $A(a)$ and role assertions $r(a, b)$ with $A \in \mathsf{N_C}$, $r \in \mathsf{N_R}$ and $a, b \in \mathsf{N_I}$; models under the standard name assumption, consistency and [certain answers](../certain-answers-over-a-tbox-and-an-abox.md) are defined as for finite ABoxes. For an [inverse role](../tboxes-of-alc-alci-alcf-and-alcfi.md) $r^- \in \mathsf{N_R^-}$ with $r \in \mathsf{N_R}$, write $r^-(a, b) \in \mathcal A$ as shorthand for $r(b, a) \in \mathcal A$.

Let $\mathcal A$ be an ABox. Regarding the sequences below as individual names, with each $b \in \mathsf{Ind}(\mathcal A)$ identified with the length-zero sequence $b$, the *unraveling* $\mathcal A^u$ of $\mathcal A$ is the (possibly infinite) ABox defined by:

- $\mathsf{Ind}(\mathcal A^u)$ is the set of finite sequences $b_0 r_0 b_1 \cdots r_{n - 1} b_n$ with $n \ge 0$, $b_0, \dots, b_n \in \mathsf{Ind}(\mathcal A)$ and $r_0, \dots, r_{n - 1} \in \mathsf{N_R} \cup \mathsf{N_R^-}$ such that $r_i(b_i, b_{i + 1}) \in \mathcal A$ for every $0 \le i < n$, and $(b_{i - 1}, r_{i - 1}^-) \neq (b_{i + 1}, r_i)$ whenever $0 < i < n$;
- for every concept assertion $A(b) \in \mathcal A$ and every $\alpha = b_0 r_0 \cdots r_{n - 1} b_n \in \mathsf{Ind}(\mathcal A^u)$ with $b_n = b$, $A(\alpha) \in \mathcal A^u$;
- for every $\alpha = b_0 r_0 \cdots r_{n - 1} b_n \in \mathsf{Ind}(\mathcal A^u)$ with $n > 0$, $r_{n - 1}(b_0 r_0 \cdots r_{n - 2} b_{n - 1}, \alpha) \in \mathcal A^u$ (meaning $s(\alpha, b_0 r_0 \cdots r_{n - 2} b_{n - 1}) \in \mathcal A^u$ when $r_{n - 1} = s^-$ with $s \in \mathsf{N_R}$).

For $\alpha = b_0 r_0 \cdots r_{n - 1} b_n \in \mathsf{Ind}(\mathcal A^u)$, write $\mathsf{tail}(\alpha) = b_n$.

An [$\mathcal{ALCFI}$-TBox](../tboxes-of-alc-alci-alcf-and-alcfi.md) $\mathcal T$ is *unraveling tolerant* if, for every finite ABox $\mathcal A$, every [ELIQ](../el-and-eli-instance-queries.md) $C(x)$ and every $a \in \mathsf{Ind}(\mathcal A)$, $\mathcal T, \mathcal A \models C(a)$ implies $\mathcal T, \mathcal A^u \models C(a)$.

## Remarks

The source's claims beyond the statement above. The source observes that the converse implication ($\mathcal T, \mathcal A^u \models q$ implies $\mathcal T, \mathcal A \models q$) holds for every $\mathcal{ALCFI}$-TBox, that the non-backtracking condition $(b_{i - 1}, r_{i - 1}^-) \neq (b_{i + 1}, r_i)$ is needed so that functional roles can still be interpreted functionally after unraveling, and that it is pointless to define unraveling tolerance for queries that need not be tree-shaped such as conjunctive queries (Section 4, p. 22).

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](../tboxes-of-alc-alci-alcf-and-alcfi.md)
- [ABoxes and their models under the standard name assumption](../aboxes-under-the-standard-name-assumption.md)
- [EL and ELI instance queries](../el-and-eli-instance-queries.md)
- [Certain answers to a query over a TBox and an ABox](../certain-answers-over-a-tbox-and-an-abox.md)

## Proof depends on

None.

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 2, p. 6 (infinite ABoxes and inverse-role assertion shorthand) and Section 4, p. 22 (unraveling $\mathcal A^u$, $\mathsf{tail}$, Definition 4.1 and Example 4.2).
