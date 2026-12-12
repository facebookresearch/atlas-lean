# Snake problems on nilpotent groups are undecidable for some generating set

**Theorem.** Let $G$ be an infinite nilpotent group with a finite generating set $S$, and suppose $G$ is not virtually $\mathbb Z$. Then there is $g\in G$ such that the infinite snake problem and the ouroboros problem for $(G,S\cup\{g\})$, in the sense of [domino snake problems](domino-snake-problems-on-groups.md), are undecidable.

For a group $G$ put $Z_0(G)=\{1_G\}$ and $Z_{i+1}(G)=\{g\in G\mid ghg^{-1}h^{-1}\in Z_i(G)\text{ for all }h\in G\}$, so that $Z_1(G)$ is the center; $G$ is *nilpotent* if $Z_i(G)=G$ for some $i\ge0$. A group is *virtually* $\mathcal P$ if one of its finite-index subgroups has the property $\mathcal P$. The statement is existential in the generating set: it adds one element to $S$, and claims nothing about $(G,S)$ itself.

## Depends on

- [Domino snake problems on finitely generated groups](domino-snake-problems-on-groups.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Group](../../../../GroupTheory/group-basics/group.md)

## Proof depends on

- [Snake problems are undecidable for a group with a central element of infinite order and a non-torsion quotient](snake-problems-with-an-infinite-order-central-element.md)

## Expansion

An infinite nilpotent group has a torsion-free element $g$ in its center, no quotient of a finitely generated nilpotent group is an infinite torsion group, and $G/\langle g\rangle$ is infinite because $G$ is not virtually cyclic; hence $G/\langle g\rangle$ is not a torsion group and the previous page applies to $(G,S\cup\{g\})$. A complete expansion also links a page for the two facts about nilpotent groups the source cites, the torsion-free central element and the quotients.

## Sources

- Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023, pp. 46–59, doi:[10.1007/978-3-031-43587-4_4](https://doi.org/10.1007/978-3-031-43587-4_4); read in arXiv:2307.12655v1 ([arXiv](https://arxiv.org/abs/2307.12655v1)), whose numbering is used: Section 6, Theorem 4 and its proof, with the upper central series and nilpotency defined at the head of that section and "virtually" in Section 2.2.
