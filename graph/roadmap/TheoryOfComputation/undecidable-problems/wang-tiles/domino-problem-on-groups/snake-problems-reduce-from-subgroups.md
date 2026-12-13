# Snake problems on a subgroup reduce to the whole group

The snake problems of a finitely generated subgroup reduce to those of the whole group once the subgroup's generators are added, and those of a group reduce to the ones for a larger generating set.

**Lemma.** Let $G$ be a group with a finite generating set $S$, let $H$ be a subgroup of $G$ with a finite generating set $T$, and let $w$ be a nonempty word over $S\cup S^{-1}$. In the sense of [domino snake problems](domino-snake-problems-on-groups.md):

1. the infinite snake problem, the ouroboros problem and the snake reachability problem for $(H,T)$ many-one reduce to the respective problems for $(G,S\cup T)$;
2. the infinite snake problem, the ouroboros problem and the snake reachability problem for $(G,S)$ many-one reduce to the respective problems for $(G,S\cup\{\bar w\})$, where $\bar w$ is the element of $G$ that $w$ represents.

## Depends on

- [Domino snake problems on finitely generated groups](domino-snake-problems-on-groups.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Proof outline

In both cases the reduction keeps the instance as it is: a tileset graph for $(H,T)$ is a tileset graph for $(G,S\cup T)$, and a tileset graph for $(G,S)$ is a tileset graph for $(G,S\cup\{\bar w\})$. A tileset graph for $(H,T)$ has edges labeled only by $T\cup T^{-1}$, so every snake, ouroboros or connecting snake it admits in $(G,S\cup T)$ moves along elements of $T\cup T^{-1}$ and, after a translation, lies in $H$; the same holds for a tileset graph for $(G,S)$ in $(G,S\cup\{\bar w\})$, whose edges never use the new generator.

## Sources

- Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023, pp. 46–59, doi:[10.1007/978-3-031-43587-4_4](https://doi.org/10.1007/978-3-031-43587-4_4); read in arXiv:2307.12655v1 ([arXiv](https://arxiv.org/abs/2307.12655v1)), whose numbering is used: Section 3.1 (General Properties), Lemma 1 and its proof.
