# The infinite snake problem on ℤ² is undecidable

No algorithm decides whether a tileset graph for $\mathbb Z^2$ with its standard generators admits a bi-infinite snake.

**Theorem.** Let $S=\{(1,0),(0,1)\}$ be the standard generating set of $\mathbb Z^2$. The infinite snake problem for $(\mathbb Z^2,S)$, in the sense of [domino snake problems](domino-snake-problems-on-groups.md), is undecidable: no algorithm decides, given a tileset graph $\Gamma$ for $(\mathbb Z^2,S)$, whether a bi-infinite $\Gamma$-snake exists.

## Depends on

- [Domino snake problems on finitely generated groups](domino-snake-problems-on-groups.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The infinite ribbon problem is undecidable](../the-infinite-ribbon-problem-is-undecidable.md)
- [Wang tiles give tileset graphs with the same snakes](wang-tiles-give-tileset-graphs-with-the-same-snakes.md)

## Proof outline

Adleman, Kari, Kari, Reishus and Sosík prove that no algorithm decides whether a finite set of Wang tiles admits an infinite ribbon (Theorem 4.2), and note that this shows the existence of infinite non-self-crossing snakes in $\mathbb Z\times\mathbb Z$ to be undecidable. For $\mathbb Z^2$ with its standard generators the Wang tiles of Aubrun and Bitar are the classical ones, and Lemma 4 of their Appendix B computes from a set $\tau$ of Wang tiles a tileset graph $\Gamma_\tau$ whose snakes are exactly the $\tau$-snakes. The map $\tau\mapsto\Gamma_\tau$ carries the undecidability to the infinite snake problem for $(\mathbb Z^2,S)$.

## Sources

- Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023, pp. 46–59, doi:[10.1007/978-3-031-43587-4_4](https://doi.org/10.1007/978-3-031-43587-4_4); read in arXiv:2307.12655v1 ([arXiv](https://arxiv.org/abs/2307.12655v1)), whose numbering is used: Theorem 1 in Section 3, which states the result for tileset graphs with a citation to Adleman, Kari, Kari and Reishus, the remark at the start of Section 3 that the snake problems were posed for Wang tiles, and Appendix B (Definition 9 and Lemma 4: Wang tiles and tileset graphs).
- Leonard Adleman, Jarkko Kari, Lila Kari, Dustin Reishus and Petr Sosík, "The undecidability of the infinite ribbon problem: implications for computing by self-assembly", *SIAM Journal on Computing* 38(6), pp. 2356–2381, 2009, doi:[10.1137/080723971](https://doi.org/10.1137/080723971): Theorem 4.2 and the discussion of the infinite snake problem after it.
