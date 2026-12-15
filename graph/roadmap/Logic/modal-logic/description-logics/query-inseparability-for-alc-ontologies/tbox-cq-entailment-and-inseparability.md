# CQ and rCQ entailment and inseparability between EL and ALC TBoxes are undecidable

Let $\mathcal{Q}$ be one of CQ and rCQ.

1. There is no algorithm that [decides](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), given an [$\mathcal{EL}$ TBox](el-concepts-and-tboxes.md) $\mathcal{T}_1$, an $\mathcal{ALC}$ TBox $\mathcal{T}_2$ and a pair $\Theta = (\Sigma_1, \Sigma_2)$ of [signatures](conjunctive-queries-and-certain-answers.md), whether $\mathcal{T}_1$ [$\Theta$-$\mathcal{Q}$ entails](query-entailment-between-tboxes.md) $\mathcal{T}_2$.
2. There is no algorithm that decides, given an $\mathcal{EL}$ TBox $\mathcal{T}_1$, an $\mathcal{ALC}$ TBox $\mathcal{T}_2$ and a pair $\Theta = (\Sigma_1, \Sigma_2)$ of signatures, whether $\mathcal{T}_1$ and $\mathcal{T}_2$ are [$\Theta$-$\mathcal{Q}$ inseparable](query-entailment-between-tboxes.md).
3. For $\mathcal{Q} = \mathrm{CQ}$, items 1 and 2 hold also with the inputs restricted to pairs $\Theta = (\Sigma_1, \Sigma_2)$ with $\Sigma_1 = \Sigma_2$, and also for [full ABox signatures](query-entailment-between-tboxes.md): no algorithm decides, given $\mathcal{T}_1$, $\mathcal{T}_2$ as above and a signature $\Sigma_2$, whether $\mathcal{T}_1$ full ABox signature $\Sigma_2$-CQ entails $\mathcal{T}_2$, and none decides whether they are full ABox signature $\Sigma_2$-CQ inseparable.

## Remarks

The source states: "Theorem 43. (i) The problem whether an $\mathcal{EL}$ TBox $\Theta$-$\mathcal{Q}$ entails an $\mathcal{ALC}$ TBox is undecidable for $\mathcal{Q} \in \{CQ, rCQ\}$. (ii) $\Theta$-$\mathcal{Q}$ inseparability between $\mathcal{EL}$ and $\mathcal{ALC}$ TBoxes is undecidable for $\mathcal{Q} \in \{CQ, rCQ\}$. (iii) For CQs, (i) and (ii) hold for full ABox signatures and for $\Theta = (\Sigma_1, \Sigma_2)$ with $\Sigma_1 = \Sigma_2$." (p. 29). Before it, the source states: "The proofs re-use the TBoxes constructed in the undecidability proofs for KBs in Theorems 20 and 22. We also show that, for CQs, these problems are still undecidable in the full ABox signature case or if one assumes that the signatures for the ABoxes and CQs coincide. It remains open whether rCQ-entailment or inseparability are still undecidable in those cases." (p. 29).

## Depends on

- [EL concepts and TBoxes](el-concepts-and-tboxes.md)
- [Conjunctive queries and certain answers over knowledge bases](conjunctive-queries-and-certain-answers.md)
- [CQ and rCQ entailment and inseparability between TBoxes](query-entailment-between-tboxes.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Σ-CQ entailment of an ALC KB by an EL KB is undecidable](cq-entailment-of-alc-kbs-by-el-kbs.md)
- [Σ-CQ inseparability between EL and ALC KBs is undecidable](cq-inseparability-of-el-and-alc-kbs.md)
- [Σ-rCQ entailment and inseparability between EL and ALC KBs are undecidable](rooted-cq-entailment-and-inseparability.md)
- [Full signature CQ and rCQ entailment and inseparability between EL and ALC KBs are undecidable](full-signature-cq-entailment-and-inseparability.md)
- [The rectangle tiling problem](rectangle-tiling-problem.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- E. Botoeva, C. Lutz, V. Ryzhikov, F. Wolter and M. Zakharyaschev, "Query inseparability for ALC ontologies", *Artificial Intelligence* 272, pp. 1–51, 2019, doi:[10.1016/j.artint.2018.09.003](https://doi.org/10.1016/j.artint.2018.09.003); read in the authors' [copy of the journal version](https://www.doc.ic.ac.uk/~ebotoeva/papers/blrwz-AIJ-19.pdf), which carries the journal pagination; its numbering agrees with [arXiv:1902.00014v1](https://arxiv.org/abs/1902.00014v1): Section 6, Theorem 43 and its proof for CQs, pp. 29–30, and Appendix B, p. 49 (the proof for rooted CQs).
- E. Botoeva, C. Lutz, V. Ryzhikov, F. Wolter and M. Zakharyaschev, "Query-based entailment and inseparability for ALC ontologies", *Proceedings of the 25th International Joint Conference on Artificial Intelligence (IJCAI 2016)*, pp. 1001–1007, 2016, [proceedings PDF](https://www.ijcai.org/proceedings/2016/0146.pdf): Theorem 9, p. 1004, the conference version of the result, for Horn-$\mathcal{ALC}$ TBoxes.
