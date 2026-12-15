# Σ-CQ inseparability between EL and ALC KBs is undecidable

There is no algorithm that [decides](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), given a [signature](conjunctive-queries-and-certain-answers.md) $\Sigma$, a consistent [$\mathcal{EL}$ KB](knowledge-bases-and-their-models.md) $\mathcal{K}_1$ and a consistent $\mathcal{ALC}$ KB $\mathcal{K}_2$, whether $\mathcal{K}_1$ and $\mathcal{K}_2$ are [$\Sigma$-CQ inseparable](query-entailment-between-knowledge-bases.md).

## Remarks

The source states: "Theorem 21. $\Sigma$-CQ inseparability between $\mathcal{EL}$ and $\mathcal{ALC}$ KBs is undecidable." (p. 15). Its proof begins: "We set $\mathcal{K}_2 = \mathcal{K}^2_{\mathrm{CQ}} \cup \mathcal{K}^1_{\mathrm{CQ}}$ and show that the following conditions are equivalent: (1) $\mathcal{K}^1_{\mathrm{CQ}}$ $\Sigma_{\mathrm{CQ}}$-CQ entails $\mathcal{K}^2_{\mathrm{CQ}}$; (2) $\mathcal{K}^1_{\mathrm{CQ}}$ and $\mathcal{K}_2$ are $\Sigma_{\mathrm{CQ}}$-CQ inseparable." (p. 15).

## Depends on

- [EL concepts and TBoxes](el-concepts-and-tboxes.md)
- [Knowledge bases and their models](knowledge-bases-and-their-models.md)
- [Conjunctive queries and certain answers over knowledge bases](conjunctive-queries-and-certain-answers.md)
- [CQ and rCQ entailment and inseparability between knowledge bases](query-entailment-between-knowledge-bases.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Σ-CQ entailment of an ALC KB by an EL KB is undecidable](cq-entailment-of-alc-kbs-by-el-kbs.md)
- [The rectangle tiling problem](rectangle-tiling-problem.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- E. Botoeva, C. Lutz, V. Ryzhikov, F. Wolter and M. Zakharyaschev, "Query inseparability for ALC ontologies", *Artificial Intelligence* 272, pp. 1–51, 2019, doi:[10.1016/j.artint.2018.09.003](https://doi.org/10.1016/j.artint.2018.09.003); read in the authors' [copy of the journal version](https://www.doc.ic.ac.uk/~ebotoeva/papers/blrwz-AIJ-19.pdf), which carries the journal pagination; its numbering agrees with [arXiv:1902.00014v1](https://arxiv.org/abs/1902.00014v1): Section 4.1, Theorem 21 and its proof, p. 15, which modifies the knowledge bases of the proof of Theorem 20.
- E. Botoeva, C. Lutz, V. Ryzhikov, F. Wolter and M. Zakharyaschev, "Query-based entailment and inseparability for ALC ontologies", *Proceedings of the 25th International Joint Conference on Artificial Intelligence (IJCAI 2016)*, pp. 1001–1007, 2016, [proceedings PDF](https://www.ijcai.org/proceedings/2016/0146.pdf): Theorem 7 (ii), p. 1003, the conference version of the result, for Horn-$\mathcal{ALC}$ KBs.
