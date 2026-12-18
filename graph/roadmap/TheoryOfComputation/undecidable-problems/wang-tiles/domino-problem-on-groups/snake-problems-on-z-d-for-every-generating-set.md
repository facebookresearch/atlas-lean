# Snake problems on ℤ^d are undecidable for every generating set

For every $d\ge2$ and every finite generating set of $\mathbb Z^d$, the infinite snake problem and the ouroboros problem are undecidable.

**Theorem.** Let $d\ge2$ and let $S$ be any finite generating set of $\mathbb Z^d$. The infinite snake problem and the ouroboros problem for $(\mathbb Z^d,S)$, in the sense of [domino snake problems](domino-snake-problems-on-groups.md), are undecidable.

## Depends on

- [Domino snake problems on finitely generated groups](domino-snake-problems-on-groups.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Snake embeddings reduce the infinite snake problem](snake-embeddings-reduce-the-infinite-snake.md)
- [Snake problems on a subgroup reduce to the whole group](snake-problems-reduce-from-subgroups.md)
- [The infinite snake problem on ℤ² is undecidable](infinite-snake-problem-on-z2-is-undecidable.md)
- [The ouroboros problem on ℤ² is undecidable](ouroboros-problem-on-z2-is-undecidable.md)

## Proof outline

As $S$ generates $\mathbb Z^d$ with $d\ge2$, it contains two generators $u$ and $v$ with $u\mathbb Z\cap v\mathbb Z=\{0\}$; the subgroup $H$ they generate is isomorphic to $\mathbb Z^2$, and there is a snake embedding of $\mathbb Z^2$ with its standard generators $\{a,b\}$ into $(H,\{u,v\})$. By the reduction along snake embeddings (Proposition 7), the problems for $(\mathbb Z^2,\{a,b\})$ reduce to those for $(H,\{u,v\})$, and since $\{u,v\}\subseteq S$, Lemma 1 reduces these in turn to the problems for $(\mathbb Z^d,S)$. The undecidability of both problems on $\mathbb Z^2$ with its standard generators (Theorem 1) carries over.

## Expansion

This node states a precise result. A good expansion adds a page for each pending prerequisite below and links it under "Proof depends on".

- The ouroboros case of Proposition 7 for the snake embedding of $(\mathbb Z^2,\{a,b\})$ into $(H,\{u,v\})$ used in the proof of Proposition 8, which needs a page.

## Sources

- Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023, pp. 46–59, doi:[10.1007/978-3-031-43587-4_4](https://doi.org/10.1007/978-3-031-43587-4_4); read in arXiv:2307.12655v1 ([arXiv](https://arxiv.org/abs/2307.12655v1)), whose numbering is used: Section 5 (Snake Embeddings), Proposition 8 and its proof, which use Proposition 7, Lemma 1 and Theorem 1.
