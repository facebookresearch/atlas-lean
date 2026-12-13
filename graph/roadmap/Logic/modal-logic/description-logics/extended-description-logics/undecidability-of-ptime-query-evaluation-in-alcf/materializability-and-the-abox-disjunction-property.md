# Materializability and the ABox disjunction property

An [$\mathcal{ALCFI}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md) $\mathcal T$ is ELIQ-[materializable](materializable-tboxes.md) if and only if it has the [ABox disjunction property](abox-disjunction-property.md) for [ELIQs](el-and-eli-instance-queries.md). An $\mathcal{ALCF}$-TBox $\mathcal T$ is ELQ-materializable if and only if it has the ABox disjunction property for ELQs.

## Remarks

The source states: "Theorem 3.10. An $\mathcal{ALCFI}$- ($\mathcal{ALCF}$-)TBox $\mathcal T$ is materializable iff it has the ABox disjunction property for ELIQs (ELQs)." (p. 16), and its proof begins: "For the nontrivial 'if' direction, let $\mathcal A$ be an ABox that is consistent w.r.t. $\mathcal T$ and such that there is no ELIQ-materialization of $\mathcal T$ and $\mathcal A$." (p. 16). Its materializability without a query language rests on its Theorem 3.9: "Because of Theorem 3.9, we sometimes speak of materializability without reference to a query language" (p. 15). The page states the theorem for ELIQ-materializability, the form the printed proof treats, and for ELQ-materializability of $\mathcal{ALCF}$-TBoxes, its analogue, which the theorem's parenthesis states.

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [EL and ELI instance queries](el-and-eli-instance-queries.md)
- [Materializations and materializable TBoxes](materializable-tboxes.md)
- [The ABox disjunction property](abox-disjunction-property.md)

## Proof depends on

- [Certain answers to a query over a TBox and an ABox](certain-answers-over-a-tbox-and-an-abox.md)
- [Compactness theorem for first-order logic](../../../../model-theory/compactness-theorem-for-first-order-logic.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 3.2, p. 16 (Theorem 3.10 and its proof), and p. 15 (the convention on materializability).
