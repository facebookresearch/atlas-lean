# CQ and rCQ entailment and inseparability between knowledge bases

Let $\mathcal{K}_1$ and $\mathcal{K}_2$ be consistent [$\mathcal{ALC}$ KBs](knowledge-bases-and-their-models.md), $\Sigma$ a [signature](conjunctive-queries-and-certain-answers.md) and $\mathcal{Q}$ one of CQ and rCQ. Then $\mathcal{K}_1$ *$\Sigma$-$\mathcal{Q}$ entails* $\mathcal{K}_2$ if, for every $\Sigma$-$\mathcal{Q}$ $\boldsymbol{q}(\boldsymbol{x})$ and every tuple $\boldsymbol{a}$ of individual names in $\mathsf{ind}(\mathcal{K}_2)$, $\mathcal{K}_2 \models \boldsymbol{q}(\boldsymbol{a})$ implies that every name of $\boldsymbol{a}$ is in $\mathsf{ind}(\mathcal{K}_1)$ and $\mathcal{K}_1 \models \boldsymbol{q}(\boldsymbol{a})$, where $\models$ denotes [certain answers](conjunctive-queries-and-certain-answers.md). The KBs $\mathcal{K}_1$ and $\mathcal{K}_2$ are *$\Sigma$-$\mathcal{Q}$ inseparable* if each $\Sigma$-$\mathcal{Q}$ entails the other. With $\Sigma$ replaced by the set $\mathsf{N_C} \cup \mathsf{N_R}$ of all concept and role names, $\mathcal{K}_1$ *full signature $\mathcal{Q}$ entails* $\mathcal{K}_2$, and $\mathcal{K}_1$ and $\mathcal{K}_2$ are *full signature $\mathcal{Q}$ inseparable*.

## Remarks

The source states: "Definition 12. Let $\mathcal{K}_1$ and $\mathcal{K}_2$ be consistent KBs, $\Sigma$ a signature, and $\mathcal{Q}$ one of CQ, rCQ, UCQ or rUCQ. We say that $\mathcal{K}_1$ *$\Sigma$-$\mathcal{Q}$-entails* $\mathcal{K}_2$ if $\mathcal{K}_2 \models \boldsymbol{q}(\boldsymbol{a})$ implies $\boldsymbol{a} \subseteq \mathsf{ind}(\mathcal{K}_1)$ and $\mathcal{K}_1 \models \boldsymbol{q}(\boldsymbol{a})$, for all $\Sigma$-$\mathcal{Q}$ $\boldsymbol{q}(\boldsymbol{x})$ and all tuples $\boldsymbol{a}$ in $\mathsf{ind}(\mathcal{K}_2)$. We say that $\mathcal{K}_1$ and $\mathcal{K}_2$ are *$\Sigma$-$\mathcal{Q}$ inseparable* if they $\Sigma$-$\mathcal{Q}$ entail each other. If $\Sigma$ is the set of all concept and role names, we say '*full signature $\mathcal{Q}$-entails*' or '*full signature $\mathcal{Q}$-inseparable*'." (p. 8).

## Depends on

- [Knowledge bases and their models](knowledge-bases-and-their-models.md)
- [Conjunctive queries and certain answers over knowledge bases](conjunctive-queries-and-certain-answers.md)

## Sources

- E. Botoeva, C. Lutz, V. Ryzhikov, F. Wolter and M. Zakharyaschev, "Query inseparability for ALC ontologies", *Artificial Intelligence* 272, pp. 1–51, 2019, doi:[10.1016/j.artint.2018.09.003](https://doi.org/10.1016/j.artint.2018.09.003); read in the authors' [copy of the journal version](https://www.doc.ic.ac.uk/~ebotoeva/papers/blrwz-AIJ-19.pdf), which carries the journal pagination; its numbering agrees with [arXiv:1902.00014v1](https://arxiv.org/abs/1902.00014v1): Section 3, Definition 12, p. 8.
- E. Botoeva, C. Lutz, V. Ryzhikov, F. Wolter and M. Zakharyaschev, "Query-based entailment and inseparability for ALC ontologies", *Proceedings of the 25th International Joint Conference on Artificial Intelligence (IJCAI 2016)*, pp. 1001–1007, 2016, [proceedings PDF](https://www.ijcai.org/proceedings/2016/0146.pdf): Definition 1, p. 1002.
