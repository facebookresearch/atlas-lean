# Σ-CQ entailment of an ALC KB by an EL KB is undecidable

There is no algorithm that [decides](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), given a [signature](conjunctive-queries-and-certain-answers.md) $\Sigma$, a consistent [$\mathcal{EL}$ KB](knowledge-bases-and-their-models.md) $\mathcal{K}_1$ and a consistent $\mathcal{ALC}$ KB $\mathcal{K}_2$, whether $\mathcal{K}_1$ [$\Sigma$-CQ entails](query-entailment-between-knowledge-bases.md) $\mathcal{K}_2$.

## Remarks

The source states: "Theorem 20. The problem whether an $\mathcal{EL}$ KB $\Sigma$-CQ entails an $\mathcal{ALC}$ KB is undecidable." (p. 14). Its proof is "by reduction of the undecidable *rectangle tiling problem*" (p. 10).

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

- E. Botoeva, C. Lutz, V. Ryzhikov, F. Wolter and M. Zakharyaschev, "Query inseparability for ALC ontologies", *Artificial Intelligence* 272, pp. 1–51, 2019, doi:[10.1016/j.artint.2018.09.003](https://doi.org/10.1016/j.artint.2018.09.003); read in the authors' [copy of the journal version](https://www.doc.ic.ac.uk/~ebotoeva/papers/blrwz-AIJ-19.pdf), which carries the journal pagination; its numbering agrees with [arXiv:1902.00014v1](https://arxiv.org/abs/1902.00014v1): Section 4.1, pp. 10–14 (the rectangle tiling problem, the knowledge bases of the reduction, Lemmas 18 and 19, which use Lemma 11, p. 8, and Theorem 17 (3), p. 9, and Theorem 20, p. 14).
- E. Botoeva, C. Lutz, V. Ryzhikov, F. Wolter and M. Zakharyaschev, "Query-based entailment and inseparability for ALC ontologies", *Proceedings of the 25th International Joint Conference on Artificial Intelligence (IJCAI 2016)*, pp. 1001–1007, 2016, [proceedings PDF](https://www.ijcai.org/proceedings/2016/0146.pdf): Theorem 7 (i), p. 1003, the conference version of the result, for Horn-$\mathcal{ALC}$ KBs.
