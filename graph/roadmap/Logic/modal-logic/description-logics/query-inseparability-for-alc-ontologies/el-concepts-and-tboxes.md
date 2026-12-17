# EL concepts and TBoxes

Let $\mathsf{N_C}$ and $\mathsf{N_R}$ be countably infinite sets of *concept names* and *role names*. The $\mathcal{ALC}$ *concepts* are the [ALC concepts](../../alc-description-logic/concept.md) over them, built from concept names with the constructors $\top$, $\bot$, $\neg C$, $C \sqcap D$, $C \sqcup D$, $\exists R.C$ and $\forall R.C$ for $R \in \mathsf{N_R}$. An $\mathcal{ALC}$ *TBox* is a finite set of concept inclusions $C \sqsubseteq D$ between $\mathcal{ALC}$ concepts (a [TBox](../../alc-description-logic/tbox.md)), where a concept equivalence $C \equiv D$ stands for the two inclusions $C \sqsubseteq D$ and $D \sqsubseteq C$. The $\mathcal{EL}$ *concepts* are the $\mathcal{ALC}$ concepts built from concept names and $\top$ with the constructors $C \sqcap D$ and $\exists R.C$ only, and an $\mathcal{EL}$ *TBox* is an $\mathcal{ALC}$ TBox all of whose concept inclusions are between $\mathcal{EL}$ concepts.

## Remarks

In the source (p. 4), description logics build concepts and roles inductively, from a countably infinite set $\mathsf{N_C}$ of *concept names* and a countably infinite set $\mathsf{N_R}$ of *role names*, by means of concept and role constructors [45]. An $\mathcal{ALC}$ *TBox* is there a finite set of $\mathcal{ALC}$ *concept inclusions* (CIs) $C \sqsubseteq D$ and $\mathcal{ALC}$ *concept equivalences* (CEs) $C \equiv D$, each CE $C \equiv D$ standing for the pair of CIs $C \sqsubseteq D$ and $D \sqsubseteq C$ (p. 4). Dropping the constructors $\bot$, $\neg$, $\sqcup$ and $\forall$ from $\mathcal{ALC}$ gives the fragment $\mathcal{EL}$, whose concepts use only $\top$, $\sqcap$ and $\exists$ [46] (p. 5).

## Depends on

- [Concept](../../alc-description-logic/concept.md)
- [TBox](../../alc-description-logic/tbox.md)

## Sources

- E. Botoeva, C. Lutz, V. Ryzhikov, F. Wolter and M. Zakharyaschev, "Query inseparability for ALC ontologies", *Artificial Intelligence* 272, pp. 1–51, 2019, doi:[10.1016/j.artint.2018.09.003](https://doi.org/10.1016/j.artint.2018.09.003); read in the authors' [copy of the journal version](https://www.doc.ic.ac.uk/~ebotoeva/papers/blrwz-AIJ-19.pdf), which carries the journal pagination; its numbering agrees with [arXiv:1902.00014v1](https://arxiv.org/abs/1902.00014v1): Section 2, pp. 4–5 (Table 3, $\mathcal{ALC}$ concepts and TBoxes, and $\mathcal{EL}$). The source credits $\mathcal{EL}$ to F. Baader, S. Brandt and C. Lutz, "Pushing the EL envelope", *Proceedings of IJCAI 2005*, pp. 364–369, its reference [46].
