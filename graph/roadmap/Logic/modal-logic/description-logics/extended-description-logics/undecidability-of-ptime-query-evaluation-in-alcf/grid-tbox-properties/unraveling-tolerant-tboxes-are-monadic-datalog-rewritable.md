# Every unraveling-tolerant ALCFI-TBox is monadic Datalog≠-rewritable for PEQ

Every [unraveling-tolerant](abox-unraveling-and-unraveling-tolerance.md) [$\mathcal{ALCFI}$-TBox](../tboxes-of-alc-alci-alcf-and-alcfi.md) is monadic [$\mathrm{Datalog}^{\neq}$-rewritable](../datalog-rewritable-tboxes.md) for [PEQ](../positive-existential-and-conjunctive-queries.md).

## Remarks

The source's claims beyond the statement above. The proof uses Lemma 4.5 (Section 4, p. 25), which constructs a monadic $\mathrm{Datalog}^{\neq}$-rewriting for every ELIQ using a finite type-set program, and, as the source says, the construction from the proof of Theorem 3.12 (Section 3.3, p. 18) extends it from ELIQs to PEQs (Section 4, p. 25).

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](../tboxes-of-alc-alci-alcf-and-alcfi.md)
- [ABox unraveling and unraveling-tolerant TBoxes](abox-unraveling-and-unraveling-tolerance.md)
- [TBoxes rewritable into Datalog with inequalities](../datalog-rewritable-tboxes.md)
- [Positive existential and conjunctive queries over concept and role names](../positive-existential-and-conjunctive-queries.md)

## Proof depends on

- [ABoxes and their models under the standard name assumption](../aboxes-under-the-standard-name-assumption.md)
- [Datalog programs with inequalities over ABoxes](../datalog-programs-with-inequalities.md)
- [EL and ELI instance queries](../el-and-eli-instance-queries.md)
- [Certain answers to a query over a TBox and an ABox](../certain-answers-over-a-tbox-and-an-abox.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 4, Theorem 4.6, p. 26, and Lemma 4.5, pp. 25–26; Section 3.3, Theorem 3.12, p. 18.
