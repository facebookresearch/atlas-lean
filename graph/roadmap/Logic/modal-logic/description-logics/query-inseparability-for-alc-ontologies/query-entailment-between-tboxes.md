# CQ and rCQ entailment and inseparability between TBoxes

Let $\mathcal{T}_1$ and $\mathcal{T}_2$ be [$\mathcal{ALC}$ TBoxes](el-concepts-and-tboxes.md), $\mathcal{Q}$ one of CQ and rCQ, and $\Theta = (\Sigma_1, \Sigma_2)$ a pair of [signatures](conjunctive-queries-and-certain-answers.md). Then $\mathcal{T}_1$ *$\Theta$-$\mathcal{Q}$ entails* $\mathcal{T}_2$ if, for every $\Sigma_1$-ABox $\mathcal{A}$ that is consistent with both $\mathcal{T}_1$ and $\mathcal{T}_2$, that is, such that the [KBs](knowledge-bases-and-their-models.md) $(\mathcal{T}_1, \mathcal{A})$ and $(\mathcal{T}_2, \mathcal{A})$ are consistent, the KB $(\mathcal{T}_1, \mathcal{A})$ [$\Sigma_2$-$\mathcal{Q}$ entails](query-entailment-between-knowledge-bases.md) the KB $(\mathcal{T}_2, \mathcal{A})$. The TBoxes $\mathcal{T}_1$ and $\mathcal{T}_2$ are *$\Theta$-$\mathcal{Q}$ inseparable* if each $\Theta$-$\mathcal{Q}$ entails the other. With $\Sigma_1$ replaced by the set $\mathsf{N_C} \cup \mathsf{N_R}$ of all concept and role names, $\mathcal{T}_1$ *full ABox signature $\Sigma_2$-$\mathcal{Q}$ entails* $\mathcal{T}_2$, and $\mathcal{T}_1$ and $\mathcal{T}_2$ are *full ABox signature $\Sigma_2$-$\mathcal{Q}$ inseparable*.

## Remarks

The source states: "Definition 40. Let $\mathcal{T}_1$ and $\mathcal{T}_2$ be TBoxes, $\mathcal{Q}$ one of CQ, rCQ, UCQ or rUCQ, and let $\Theta = (\Sigma_1, \Sigma_2)$ be a pair of signatures. We say that $\mathcal{T}_1$ *$\Theta$-$\mathcal{Q}$ entails* $\mathcal{T}_2$ if, for every $\Sigma_1$-ABox $\mathcal{A}$ that is consistent with both $\mathcal{T}_1$ and $\mathcal{T}_2$, the KB $(\mathcal{T}_1, \mathcal{A})$ $\Sigma_2$-$\mathcal{Q}$ entails the KB $(\mathcal{T}_2, \mathcal{A})$. $\mathcal{T}_1$ and $\mathcal{T}_2$ are *$\Theta$-$\mathcal{Q}$ inseparable* if they $\Theta$-$\mathcal{Q}$ entail each other. If $\Sigma_1$ is the set of all concept and role names, we say '*full ABox signature $\Sigma_2$-$\mathcal{Q}$ entails*' or '*full ABox signature $\Sigma_2$-$\mathcal{Q}$ inseparable*'." (p. 28).

## Depends on

- [EL concepts and TBoxes](el-concepts-and-tboxes.md)
- [Knowledge bases and their models](knowledge-bases-and-their-models.md)
- [Conjunctive queries and certain answers over knowledge bases](conjunctive-queries-and-certain-answers.md)
- [CQ and rCQ entailment and inseparability between knowledge bases](query-entailment-between-knowledge-bases.md)

## Sources

- E. Botoeva, C. Lutz, V. Ryzhikov, F. Wolter and M. Zakharyaschev, "Query inseparability for ALC ontologies", *Artificial Intelligence* 272, pp. 1–51, 2019, doi:[10.1016/j.artint.2018.09.003](https://doi.org/10.1016/j.artint.2018.09.003); read in the authors' [copy of the journal version](https://www.doc.ic.ac.uk/~ebotoeva/papers/blrwz-AIJ-19.pdf), which carries the journal pagination; its numbering agrees with [arXiv:1902.00014v1](https://arxiv.org/abs/1902.00014v1): Section 6, Definition 40, p. 28.
- E. Botoeva, C. Lutz, V. Ryzhikov, F. Wolter and M. Zakharyaschev, "Query-based entailment and inseparability for ALC ontologies", *Proceedings of the 25th International Joint Conference on Artificial Intelligence (IJCAI 2016)*, pp. 1001–1007, 2016, [proceedings PDF](https://www.ijcai.org/proceedings/2016/0146.pdf): Definition 3, p. 1003.
