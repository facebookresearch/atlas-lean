# Snake problems on virtually nilpotent groups are undecidable for some generating set

**Corollary.** Let $G$ be a finitely generated infinite virtually [nilpotent](../../../../GroupTheory/commutators-and-engel-conditions/nilpotent-group.md) group that is not virtually $\mathbb Z$. Then there is a finite generating set $S$ such that the infinite snake problem and the ouroboros problem for $(G,S)$, in the sense of [domino snake problems](domino-snake-problems-on-groups.md), are undecidable.

A group is *virtually* $\mathcal P$ if one of its finite-index subgroups has the property $\mathcal P$. The statement is existential in the generating set: the source does not claim undecidability for every generating set of a virtually nilpotent group, as it does for $\mathbb Z^d$.

## Depends on

- [Domino snake problems on finitely generated groups](domino-snake-problems-on-groups.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Group](../../../../GroupTheory/group-basics/group.md)
- [Nilpotent group](../../../../GroupTheory/commutators-and-engel-conditions/nilpotent-group.md)
- [Index of a subgroup](../../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md), for "virtually"

## Proof depends on

- [Snake problems on nilpotent groups are undecidable for some generating set](snake-problems-on-nilpotent-groups.md)

## Expansion

A finite-index nilpotent subgroup $H$ of $G$ is finitely generated, infinite and not virtually $\mathbb Z$, so the previous page gives a finite generating set $T$ of $H$ for which both problems are undecidable. Any tileset graph for $(H,T)$ is a tileset graph for $(G,S\cup T)$ for a finite generating set $S$ of $G$, which gives many-one reductions of both problems from $(H,T)$ to $(G,S\cup T)$. A complete expansion links a page for those reductions, the source's Lemma 1, which belongs to its Section 3 and so to the neighbouring node on $\mathbb Z^d$, and a page for the passage to a finite-index subgroup: such a subgroup of a finitely generated group is finitely generated, and it is neither finite nor virtually $\mathbb Z$ when $G$ is neither.

## Sources

- Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023, pp. 46–59, doi:[10.1007/978-3-031-43587-4_4](https://doi.org/10.1007/978-3-031-43587-4_4); read in arXiv:2307.12655v1 ([arXiv](https://arxiv.org/abs/2307.12655v1)), whose numbering is used: Section 6, Corollary 2, with Lemma 1 in Section 3 for the reduction from a subgroup and "virtually" in Section 2.2.
