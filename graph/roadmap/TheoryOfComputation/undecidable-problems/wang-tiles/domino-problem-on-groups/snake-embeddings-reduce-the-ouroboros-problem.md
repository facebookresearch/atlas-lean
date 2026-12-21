# Snake embeddings reduce the ouroboros problem

A snake embedding of one finitely generated group into another reduces the ouroboros problem of the first group to that of the second.

**Theorem.** Let $G$ and $H$ be groups with finite generating sets $S$ and $T$, and suppose that there is a [snake embedding](snake-embeddings.md) of $(G,S)$ into $(H,T)$. Then the ouroboros problem for $(G,S)$, in the sense of [domino snake problems](domino-snake-problems-on-groups.md), many-one reduces to the ouroboros problem for $(H,T)$.

## Remarks

This is the ouroboros case of the source's Proposition 7 (Section 5, p. 9), which states both reductions together, for the infinite snake problem and for the ouroboros problem. Its infinite snake case is [Snake embeddings reduce the infinite snake problem](snake-embeddings-reduce-the-infinite-snake.md). The source's proof of Proposition 7 (pp. 16–17) treats the infinite snake problem and then states that the same procedure applies to the ouroboros problem, since every left translate of an ouroboros by an element of $G$ is again an ouroboros (p. 17).

## Depends on

- [Snake embeddings between finitely generated groups](snake-embeddings.md)
- [Domino snake problems on finitely generated groups](domino-snake-problems-on-groups.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Snake embeddings reduce the infinite snake problem](snake-embeddings-reduce-the-infinite-snake.md): the same construction.

## Sources

- Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023, pp. 46–59, doi:[10.1007/978-3-031-43587-4_4](https://doi.org/10.1007/978-3-031-43587-4_4); read in the PDF of arXiv:2307.12655v1 ([arXiv](https://arxiv.org/pdf/2307.12655v1)), whose numbering and page numbers are used: Section 5 (Snake Embeddings), Proposition 7, p. 9, and its proof in the appendix, pp. 16–17, whose last sentence treats the ouroboros problem.
