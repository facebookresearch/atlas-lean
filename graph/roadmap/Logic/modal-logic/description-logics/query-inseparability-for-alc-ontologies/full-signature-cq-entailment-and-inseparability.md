# Full signature CQ and rCQ entailment and inseparability between EL and ALC KBs are undecidable

Let $\mathcal{Q}$ be one of CQ and rCQ.

1. There is no algorithm that [decides](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), given a consistent [$\mathcal{EL}$ KB](knowledge-bases-and-their-models.md) $\mathcal{K}_1$ and a consistent $\mathcal{ALC}$ KB $\mathcal{K}_2$, whether $\mathcal{K}_1$ [full signature $\mathcal{Q}$ entails](query-entailment-between-knowledge-bases.md) $\mathcal{K}_2$.
2. There is no algorithm that decides, given a consistent $\mathcal{EL}$ KB $\mathcal{K}_1$ and a consistent $\mathcal{ALC}$ KB $\mathcal{K}_2$, whether $\mathcal{K}_1$ and $\mathcal{K}_2$ are [full signature $\mathcal{Q}$ inseparable](query-entailment-between-knowledge-bases.md).

## Remarks

The source states: "Theorem 24. (i) The problem whether an $\mathcal{EL}$ KB full signature-(r)CQ entails an $\mathcal{ALC}$ KB is undecidable. (ii) Full signature-(r)CQ inseparability between $\mathcal{EL}$ and $\mathcal{ALC}$ KBs is undecidable." (p. 18). Before it, the source states: "Now, to prove undecidability of full signature (r)CQ entailment and inseparability, we apply Theorem 23 to the KBs constructed in the proofs of Theorems 20, 21 and 22." (p. 18).

## Depends on

- [EL concepts and TBoxes](el-concepts-and-tboxes.md)
- [Knowledge bases and their models](knowledge-bases-and-their-models.md)
- [Conjunctive queries and certain answers over knowledge bases](conjunctive-queries-and-certain-answers.md)
- [CQ and rCQ entailment and inseparability between knowledge bases](query-entailment-between-knowledge-bases.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Σ-CQ entailment of an ALC KB by an EL KB is undecidable](cq-entailment-of-alc-kbs-by-el-kbs.md)
- [Σ-CQ inseparability between EL and ALC KBs is undecidable](cq-inseparability-of-el-and-alc-kbs.md)
- [Σ-rCQ entailment and inseparability between EL and ALC KBs are undecidable](rooted-cq-entailment-and-inseparability.md)
- [The rectangle tiling problem](rectangle-tiling-problem.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- E. Botoeva, C. Lutz, V. Ryzhikov, F. Wolter and M. Zakharyaschev, "Query inseparability for ALC ontologies", *Artificial Intelligence* 272, pp. 1–51, 2019, doi:[10.1016/j.artint.2018.09.003](https://doi.org/10.1016/j.artint.2018.09.003); read in the authors' [copy of the journal version](https://www.doc.ic.ac.uk/~ebotoeva/papers/blrwz-AIJ-19.pdf), which carries the journal pagination; its numbering agrees with [arXiv:1902.00014v1](https://arxiv.org/abs/1902.00014v1): Section 4.3, pp. 16–18 (the abstraction of concept names, which the source attributes to C. Lutz and F. Wolter, "Non-uniform data complexity of query answering in description logics", *Proceedings of KR 2012*, pp. 297–307, its reference [57], Theorem 23 and its proof, and Theorem 24).
- E. Botoeva, C. Lutz, V. Ryzhikov, F. Wolter and M. Zakharyaschev, "Query-based entailment and inseparability for ALC ontologies", *Proceedings of the 25th International Joint Conference on Artificial Intelligence (IJCAI 2016)*, pp. 1001–1007, 2016, [proceedings PDF](https://www.ijcai.org/proceedings/2016/0146.pdf): Theorem 7 (iii), p. 1003, the conference version of the result, for Horn-$\mathcal{ALC}$ KBs.
