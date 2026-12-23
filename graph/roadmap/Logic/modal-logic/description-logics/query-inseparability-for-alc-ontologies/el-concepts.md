# EL concepts

Let $\mathsf{N_C}$ and $\mathsf{N_R}$ be countably infinite sets of *concept names* and *role names*. The [$\mathcal{ALC}$ concepts](../../alc-description-logic/concept.md) over them are built from concept names with the constructors $\top$, $\bot$, $\neg C$, $C \sqcap D$, $C \sqcup D$, $\exists R.C$ and $\forall R.C$ for $R \in \mathsf{N_R}$.

The $\mathcal{EL}$ *concepts* are the least class of these concepts containing every concept name and $\top$ and closed under conjunction $C \sqcap D$ and existential restriction $\exists R.C$ for each role name $R$.

## Remarks

The source's claims beyond the statement above. In the source (p. 4), description logics build concepts and roles inductively, from a countably infinite set $\mathsf{N_C}$ of *concept names* and a countably infinite set $\mathsf{N_R}$ of *role names*, by means of concept and role constructors [45]. Dropping the constructors $\bot$, $\neg$, $\sqcup$ and $\forall$ from $\mathcal{ALC}$ gives the fragment $\mathcal{EL}$, whose concepts use only $\top$, $\sqcap$ and $\exists$ [46] (p. 5).

## Sources

- E. Botoeva, C. Lutz, V. Ryzhikov, F. Wolter and M. Zakharyaschev, "Query inseparability for ALC ontologies", *Artificial Intelligence* 272, pp. 1–51, 2019, doi:[10.1016/j.artint.2018.09.003](https://doi.org/10.1016/j.artint.2018.09.003); read in the authors' copy of the journal version, which carries the journal pagination; its numbering agrees with [arXiv:1902.00014v1](https://arxiv.org/abs/1902.00014v1): Section 2, pp. 4–5 (Table 3, $\mathcal{ALC}$ concepts and TBoxes, and $\mathcal{EL}$). The source credits $\mathcal{EL}$ to F. Baader, S. Brandt and C. Lutz, "Pushing the EL envelope", *Proceedings of IJCAI 2005*, pp. 364–369, its reference [46].
