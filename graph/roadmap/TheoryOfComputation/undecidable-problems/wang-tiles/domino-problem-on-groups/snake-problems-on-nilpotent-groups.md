# Snake problems on infinite finitely generated nilpotent groups that are not virtually cyclic are undecidable for some generating set

**Theorem.** Let $G$ be an infinite [nilpotent](../../../../GroupTheory/commutators-and-engel-conditions/nilpotent-group.md) group with a finite generating set $S$, and suppose $G$ is not virtually $\mathbb Z$. Then there is $g\in G$ such that the infinite snake problem and the ouroboros problem for $(G,S\cup\{g\})$, in the sense of [domino snake problems](domino-snake-problems-on-groups.md), are undecidable.

A group is *virtually* $\mathcal P$ if one of its finite-index subgroups has the property $\mathcal P$. The statement is existential in the generating set: it adds one element to $S$, and claims nothing about $(G,S)$ itself.

## Depends on

- [Domino snake problems on finitely generated groups](domino-snake-problems-on-groups.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Group](../../../../GroupTheory/group-basics/group.md)
- [Nilpotent group](../../../../GroupTheory/commutators-and-engel-conditions/nilpotent-group.md)
- [Index of a subgroup](../../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md), for "virtually"

## Proof depends on

- [Undecidable snake problems after adjoining an infinite-order central generator g when G/⟨g⟩ is not torsion](snake-problems-with-an-infinite-order-central-element.md)

## Expansion

A finitely generated infinite nilpotent group has an element $g$ of infinite order in its center, no quotient of a finitely generated nilpotent group is an infinite torsion group, and $G/\langle g\rangle$ is infinite because $G$ is not virtually cyclic; hence $G/\langle g\rangle$ is not a torsion group and the previous page applies to $(G,S\cup\{g\})$. A complete expansion links a page for each of those three facts about nilpotent groups: the central element of infinite order of a finitely generated infinite nilpotent group, the quotients, which the source takes from Clement, Majewicz and Zyman, *The Theory of Nilpotent Groups* (Birkhäuser, 2017), as cited in the source's proof of Theorem 4, and the infiniteness of $G/\langle g\rangle$ for a group that is not virtually cyclic.

## Sources

- Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023, pp. 46–59, doi:[10.1007/978-3-031-43587-4_4](https://doi.org/10.1007/978-3-031-43587-4_4); read in arXiv:2307.12655v1 ([arXiv](https://arxiv.org/abs/2307.12655v1)), whose numbering is used: Section 6, Theorem 4 and its proof, with the upper central series and nilpotency defined at the head of that section and "virtually" in Section 2.2.
