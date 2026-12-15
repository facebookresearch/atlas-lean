# Σ-rCQ entailment and inseparability between EL and ALC KBs are undecidable

1. There is no algorithm that [decides](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), given a [signature](conjunctive-queries-and-certain-answers.md) $\Sigma$, a consistent [$\mathcal{EL}$ KB](knowledge-bases-and-their-models.md) $\mathcal{K}_1$ and a consistent $\mathcal{ALC}$ KB $\mathcal{K}_2$, whether $\mathcal{K}_1$ [$\Sigma$-rCQ entails](query-entailment-between-knowledge-bases.md) $\mathcal{K}_2$.
2. There is no algorithm that decides, given a signature $\Sigma$, a consistent $\mathcal{EL}$ KB $\mathcal{K}_1$ and a consistent $\mathcal{ALC}$ KB $\mathcal{K}_2$, whether $\mathcal{K}_1$ and $\mathcal{K}_2$ are [$\Sigma$-rCQ inseparable](query-entailment-between-knowledge-bases.md).

## Remarks

The source states: "Theorem 22. (i) The problem whether an $\mathcal{EL}$ KB $\Sigma$-rCQ entails an $\mathcal{ALC}$ KB is undecidable. (ii) $\Sigma$-rCQ inseparability between $\mathcal{EL}$ and $\mathcal{ALC}$ KBs is undecidable." (p. 15). Before it, the source states: "We now sketch how the KBs defined above can be modified to show that rCQ-entailment and inseparability are indeed undecidable. Detailed proofs are given in the appendix." (p. 15).

## Depends on

- [EL concepts and TBoxes](el-concepts-and-tboxes.md)
- [Knowledge bases and their models](knowledge-bases-and-their-models.md)
- [Conjunctive queries and certain answers over knowledge bases](conjunctive-queries-and-certain-answers.md)
- [CQ and rCQ entailment and inseparability between knowledge bases](query-entailment-between-knowledge-bases.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The rectangle tiling problem](rectangle-tiling-problem.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- E. Botoeva, C. Lutz, V. Ryzhikov, F. Wolter and M. Zakharyaschev, "Query inseparability for ALC ontologies", *Artificial Intelligence* 272, pp. 1–51, 2019, doi:[10.1016/j.artint.2018.09.003](https://doi.org/10.1016/j.artint.2018.09.003); read in the authors' [copy of the journal version](https://www.doc.ic.ac.uk/~ebotoeva/papers/blrwz-AIJ-19.pdf), which carries the journal pagination; its numbering agrees with [arXiv:1902.00014v1](https://arxiv.org/abs/1902.00014v1): Section 4.2, Theorem 22 and the sketch of its proof, pp. 15–16, and Appendix A, pp. 46–49 (Lemmas 61 and 62 and the proof of part (ii)).
- E. Botoeva, C. Lutz, V. Ryzhikov, F. Wolter and M. Zakharyaschev, "Query-based entailment and inseparability for ALC ontologies", *Proceedings of the 25th International Joint Conference on Artificial Intelligence (IJCAI 2016)*, pp. 1001–1007, 2016, [proceedings PDF](https://www.ijcai.org/proceedings/2016/0146.pdf): Theorem 7 (i) and (ii), p. 1003, the conference version of the result, for Horn-$\mathcal{ALC}$ KBs.
