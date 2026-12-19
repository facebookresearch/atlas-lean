# Wang tiles give tileset graphs with the same snakes

A finite set of Wang tiles on a finitely generated group can be turned, effectively, into a tileset graph whose snakes are exactly the snakes of the Wang tiles.

Let $G$ be a group with a finite generating set $S$ and let $C$ be a finite set of colors. A *Wang tile* for $(G,S)$ is a map $\theta:S\cup S^{-1}\to C$, which colors the side of the tile in each direction $s\in S\cup S^{-1}$. For a finite set $\tau$ of Wang tiles and $I$ equal to $\mathbb Z$, $\mathbb N$ or an interval of integers, a *$\tau$-snake* is a pair $(\omega,\zeta)$ of an injective map $\omega:I\to G$ with $d\omega_i=\omega(i)^{-1}\omega(i+1)\in S\cup S^{-1}$ for consecutive $i,i+1\in I$, and a map $\zeta:I\to\tau$ such that $\zeta(i)(d\omega_i)=\zeta(i+1)(d\omega_i^{-1})$ for consecutive $i,i+1\in I$: consecutive tiles have the same color on their shared side.

**Lemma.** For every finite set $\tau$ of Wang tiles for $(G,S)$ there is a [tileset graph](domino-snake-problems-on-groups.md) $\Gamma_\tau$ for $(G,S)$, computable from $\tau$, such that a pair $(\omega,\zeta)$ is a $\Gamma_\tau$-snake if and only if it is a $\tau$-snake.

## Depends on

- [Domino snake problems on finitely generated groups](domino-snake-problems-on-groups.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Proof outline

The graph $\Gamma_\tau$ has the tiles of $\tau$ as its vertices, and an edge labeled $s\in S\cup S^{-1}$ from $\theta_1$ to $\theta_2$ exactly when $\theta_1(s)=\theta_2(s^{-1})$. This condition is symmetric under exchanging $(\theta_1,s)$ with $(\theta_2,s^{-1})$, so $\Gamma_\tau$ is a tileset graph, and its edges are exactly the adjacency rules of the Wang tiles.

## Sources

- Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023, pp. 46–59, doi:[10.1007/978-3-031-43587-4_4](https://doi.org/10.1007/978-3-031-43587-4_4); read in arXiv:2307.12655v1 ([arXiv](https://arxiv.org/abs/2307.12655v1)), whose numbering is used: Appendix B (Equivalence between Wang tiles and Tileset graphs), Definition 9 and Lemma 4 with its proof.
