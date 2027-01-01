# CQ and rCQ entailment and inseparability between TBoxes

Let $\mathcal{T}_1$ and $\mathcal{T}_2$ be [$\mathcal{ALC}$ TBoxes](../../alc-description-logic/tbox.md), $\mathcal{Q}$ one of CQ and rCQ, and $\Theta = (\Sigma_1, \Sigma_2)$ a pair of [signatures](conjunctive-queries-and-certain-answers.md). Then $\mathcal{T}_1$ *$\Theta$-$\mathcal{Q}$ entails* $\mathcal{T}_2$ if, for every $\Sigma_1$-ABox $\mathcal{A}$ that is consistent with both $\mathcal{T}_1$ and $\mathcal{T}_2$, that is, such that the [KBs](knowledge-bases-and-their-models.md) $(\mathcal{T}_1, \mathcal{A})$ and $(\mathcal{T}_2, \mathcal{A})$ are consistent, the KB $(\mathcal{T}_1, \mathcal{A})$ [$\Sigma_2$-$\mathcal{Q}$ entails](query-entailment-between-knowledge-bases.md) the KB $(\mathcal{T}_2, \mathcal{A})$. The TBoxes $\mathcal{T}_1$ and $\mathcal{T}_2$ are *$\Theta$-$\mathcal{Q}$ inseparable* if each $\Theta$-$\mathcal{Q}$ entails the other. With $\Sigma_1$ replaced by the set $\mathsf{N_C} \cup \mathsf{N_R}$ of all concept and role names, $\mathcal{T}_1$ *full ABox signature $\Sigma_2$-$\mathcal{Q}$ entails* $\mathcal{T}_2$, and $\mathcal{T}_1$ and $\mathcal{T}_2$ are *full ABox signature $\Sigma_2$-$\mathcal{Q}$ inseparable*.

## Remarks

Definition 40 of the source (p. 28) takes TBoxes $\mathcal{T}_1$, $\mathcal{T}_2$, a query class $\mathcal{Q}$ among CQ, rCQ, UCQ and rUCQ, and a pair of signatures $\Theta = (\Sigma_1, \Sigma_2)$. Then $\mathcal{T}_1$ *$\Theta$-$\mathcal{Q}$ entails* $\mathcal{T}_2$ when, for each $\Sigma_1$-ABox $\mathcal{A}$ consistent with $\mathcal{T}_1$ and with $\mathcal{T}_2$, the KB $(\mathcal{T}_1, \mathcal{A})$ $\Sigma_2$-$\mathcal{Q}$ entails $(\mathcal{T}_2, \mathcal{A})$; the two TBoxes are *$\Theta$-$\mathcal{Q}$ inseparable* when the entailment holds both ways. When $\Sigma_1$ consists of all concept and role names, the source speaks of *full ABox signature $\Sigma_2$-$\mathcal{Q}$* entailment and inseparability.

## Depends on

- [TBox](../../alc-description-logic/tbox.md)
- [Knowledge bases and their models](knowledge-bases-and-their-models.md)
- [Conjunctive queries and certain answers over knowledge bases](conjunctive-queries-and-certain-answers.md)
- [CQ and rCQ entailment and inseparability between knowledge bases](query-entailment-between-knowledge-bases.md)

## Sources

- E. Botoeva, C. Lutz, V. Ryzhikov, F. Wolter and M. Zakharyaschev, "Query inseparability for ALC ontologies", *Artificial Intelligence* 272, pp. 1–51, 2019, doi:[10.1016/j.artint.2018.09.003](https://doi.org/10.1016/j.artint.2018.09.003); read in the authors' [copy of the journal version](https://www.doc.ic.ac.uk/~ebotoeva/papers/blrwz-AIJ-19.pdf), which carries the journal pagination; its numbering agrees with [arXiv:1902.00014v1](https://arxiv.org/abs/1902.00014v1): Section 6, Definition 40, p. 28.
- E. Botoeva, C. Lutz, V. Ryzhikov, F. Wolter and M. Zakharyaschev, "Query-based entailment and inseparability for ALC ontologies", *Proceedings of the 25th International Joint Conference on Artificial Intelligence (IJCAI 2016)*, pp. 1001–1007, 2016, [proceedings PDF](https://www.ijcai.org/proceedings/2016/0146.pdf): Definition 3, p. 1003.
