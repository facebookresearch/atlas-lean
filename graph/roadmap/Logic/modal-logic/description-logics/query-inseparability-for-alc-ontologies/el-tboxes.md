# EL TBoxes

Let $\mathsf{N_C}$ and $\mathsf{N_R}$ be countably infinite sets of *concept names* and *role names*. An [$\mathcal{ALC}$ TBox](../../alc-description-logic/tbox.md) is a finite set of concept inclusions $C \sqsubseteq D$ between [$\mathcal{ALC}$ concepts](../../alc-description-logic/concept.md) over these sets, with [concept equivalences](alc-concept-equivalences.md) understood as pairs of inclusions.

Such a TBox is an $\mathcal{EL}$ *TBox* if and only if both $C$ and $D$ are [$\mathcal{EL}$ concepts](el-concepts.md) for every inclusion $C \sqsubseteq D$ in it. Order and repetition do not matter, and the empty TBox satisfies this condition.

## Sources

- E. Botoeva, C. Lutz, V. Ryzhikov, F. Wolter and M. Zakharyaschev, "Query inseparability for ALC ontologies", *Artificial Intelligence* 272, pp. 1–51, 2019, doi:[10.1016/j.artint.2018.09.003](https://doi.org/10.1016/j.artint.2018.09.003); read in the authors' copy of the journal version, which carries the journal pagination; its numbering agrees with [arXiv:1902.00014v1](https://arxiv.org/abs/1902.00014v1): Section 2, pp. 4–5 (Table 3, $\mathcal{ALC}$ concepts and TBoxes, and $\mathcal{EL}$). The source credits $\mathcal{EL}$ to F. Baader, S. Brandt and C. Lutz, "Pushing the EL envelope", *Proceedings of IJCAI 2005*, pp. 364–369, its reference [46].
