# Snake problems on virtually nilpotent groups are undecidable for some generating set

Every finitely generated infinite virtually nilpotent group that is not virtually cyclic has a finite generating set for which the infinite snake problem and the ouroboros problem are undecidable.

**Theorem.** Let $G$ be a finitely generated infinite nilpotent group that is not virtually $\mathbb Z$, and $S$ a finite generating set. Then there is $g\in G$ such that the infinite snake problem and the ouroboros problem for $(G,S\cup\{g\})$, in the sense of [domino snake problems](domino-snake-problems-on-groups.md), are undecidable.

**Corollary.** Every finitely generated infinite virtually nilpotent group $G$ that is not virtually $\mathbb Z$ has a finite generating set $S$ for which the infinite snake problem and the ouroboros problem for $(G,S)$ are undecidable.

## Depends on

- [Domino snake problems on finitely generated groups](domino-snake-problems-on-groups.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Snake embeddings reduce the infinite snake problem](snake-embeddings-reduce-the-infinite-snake.md)
- [Snake problems on a subgroup reduce to the whole group](snake-problems-reduce-from-subgroups.md)
- [The infinite snake problem on ℤ² is undecidable](infinite-snake-problem-on-z2-is-undecidable.md)
- [The ouroboros problem on ℤ² is undecidable](ouroboros-problem-on-z2-is-undecidable.md)

## Expansion

If $G$ has an element $g$ of infinite order in its center and $G/\langle g\rangle$ is not a torsion group, there is a snake embedding of $\mathbb Z^2$ with its standard generators into $(G,S\cup\{g\})$: one copy of $\mathbb Z$ is $\langle g\rangle$, and the other comes from a periodic point $w^\infty$ of the skeleton subshift $X_{G/\langle g\rangle,S}$ of the quotient, which exists because $G/\langle g\rangle$ is not a torsion group (Proposition 9 and the proof of Lemma 2 in the appendix of the source), so that no factor of $w^\infty$ evaluates to a power of $g$. A finitely generated infinite nilpotent group has a torsion-free central element $g$; no quotient of it is an infinite torsion group, and $G/\langle g\rangle$ is infinite when $G$ is not virtually cyclic. The undecidability for $\mathbb Z^2$ then transfers through the embedding, and to finite-index overgroups.

A good expansion also adds a page for each pending prerequisite below and links it under "Proof depends on".

- The ouroboros case of Proposition 7 for the snake embedding of Lemma 2, which needs a page.

## Sources

- Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023, pp. 46–59, doi:[10.1007/978-3-031-43587-4_4](https://doi.org/10.1007/978-3-031-43587-4_4); read in arXiv:2307.12655v1 ([arXiv](https://arxiv.org/abs/2307.12655v1)), whose numbering is used: Section 6 (Virtually Nilpotent Groups): Lemma 2, Propositions 9 and 10, Theorem 4 and Corollary 2.
