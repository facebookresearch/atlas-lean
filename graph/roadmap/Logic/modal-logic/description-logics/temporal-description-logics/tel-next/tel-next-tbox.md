# TBoxes of the temporal description logic TEL◯

Fix three pairwise disjoint sets, each countably infinite: the *individual names* $\mathsf{N_I}$, the *concept names* $\mathsf{N_C}$ and the *role names* $\mathsf{N_R}$. The role names split into two disjoint sets with union $\mathsf{N_R}$, the *rigid role names* $\mathsf{N_R^{rig}}$ and the *local role names* $\mathsf{N_R^{loc}}$. A $\mathcal{TEL}^{\bigcirc}$-*TBox* is a finite set $\mathcal T$ whose elements, its *concept inclusions*, each have one of the forms

$$
A \sqsubseteq \bigcirc^n B, \qquad A \sqcap A' \sqsubseteq B, \qquad \exists r.A \sqsubseteq B, \qquad A \sqsubseteq \exists r.B,
$$

where $A, A', B \in \mathsf{N_C}$, $r \in \mathsf{N_R}$ and $n \in \mathbb Z$. For $n = 0$, $n = 1$ and $n = -1$ the first form is also written $A \sqsubseteq B$, $A \sqsubseteq \bigcirc B$ and $A \sqsubseteq \bigcirc^- B$. The last three forms are concept inclusions between [$\mathcal{EL}$ concepts](../../query-inseparability-for-alc-ontologies/el-concepts-and-tboxes.md); the first adds the temporal operator $\bigcirc^n$. For a TBox $\mathcal T$, the sets $\mathsf{N_C}(\mathcal T)$, $\mathsf{N_R}(\mathcal T)$, $\mathsf{N_R^{rig}}(\mathcal T)$ and $\mathsf{N_R^{loc}}(\mathcal T)$ consist of the concept names, the role names, the rigid role names and the local role names occurring in $\mathcal T$. The *size* $|\mathcal T|$ of $\mathcal T$ is the length, in symbols, of $\mathcal T$ written out with every integer in unary.

The page assumes that $\mathsf{N_R^{rig}}$ and $\mathsf{N_R^{loc}}$ are both infinite.

## Remarks

The source's claims beyond the statement above. The source takes TEL◯-TBoxes to be in the normal form of its reference [27] (Section 2.1, p. 2), and its introduction presents TEL as a temporal extension of $\mathcal{EL}$ due to Gutiérrez-Basulto et al., its reference [27] (Section 1, p. 1). The source does not say whether $\mathsf{N_R^{rig}}$ and $\mathsf{N_R^{loc}}$ are infinite; the page adds that they are.

## Depends on

- [EL concepts and TBoxes](../../query-inseparability-for-alc-ontologies/el-concepts-and-tboxes.md)

## Sources

- C. Bourgaux, A. Gnatenko and M. Thomazo, "Analysing temporal reasoning in description logics using formal grammars", in *ECAI 2025*, Frontiers in Artificial Intelligence and Applications, IOS Press, 2025, doi:[10.3233/FAIA251004](https://doi.org/10.3233/FAIA251004); read in its extended version [arXiv:2508.00575v1](https://arxiv.org/abs/2508.00575v1), whose numbering and page numbers are used: Section 1, p. 1, and Section 2.1, paragraph "Syntax", p. 2. The authors' extended abstract, *Analysing temporal reasoning in description logics using formal grammars (IJCAI extended abstract)*, in *Proceedings of the Thirty-Fifth International Joint Conference on Artificial Intelligence (IJCAI 2026)*, pp. 8232–8236, doi:[10.24963/ijcai.2026/918](https://doi.org/10.24963/ijcai.2026/918), gives the same definitions in Section 2, p. 8233.
