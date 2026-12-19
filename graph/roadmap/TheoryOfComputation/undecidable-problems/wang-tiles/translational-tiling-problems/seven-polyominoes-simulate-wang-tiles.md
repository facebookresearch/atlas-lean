# Seven polyominoes simulate Wang tiles

The seven polyominoes constructed from a nonempty Wang tile set tile the plane exactly when the Wang tiles do, and the construction preserves aperiodicity.

**Theorem.** Let $W$ be a nonempty finite Wang tile set, presented as a finite list of edge-colour quadruples with its finitely many colours encoded by natural numbers. From this list, an algorithm computes the finite sets of unit cells of its [seven-polyomino system](seven-polyomino-interlacing-construction.md) $P(W)$. The output is exactly seven connected polyominoes, and $P(W)$ tiles the plane by translations if and only if $W$ admits a valid tiling.

For a tiling by $P(W)$, let $A_p\subseteq\mathbb{R}^2$ be the set of translation vectors at which the polyomino $p\in P(W)$ occurs. Call the tiling *periodic* if there are two nonparallel vectors $u,v\in\mathbb{R}^2$ such that $A_p+u=A_p$ and $A_p+v=A_p$ for every $p\in P(W)$. If $W$ is aperiodic, then $P(W)$ tiles the plane but admits no periodic tiling in this sense.

## Depends on

- [Seven-polyomino interlacing construction](seven-polyomino-interlacing-construction.md)
- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Connector rigidity for the seven-polyomino system](connector-rigidity-for-seven-polyominoes.md)

## Sources

- Chao Yang and Zhujun Zhang, "Translational aperiodic sets of 7 polyominoes", *Science China Mathematics*, 2026 (published online), doi:[10.1007/s11425-025-2593-4](https://doi.org/10.1007/s11425-025-2593-4); numbering of arXiv:2412.17382v1 ([arXiv](https://arxiv.org/abs/2412.17382v1)): Section 2.3, especially “Filling the gaps”, the conclusion of the proof of Theorem 2, and the aperiodicity transfer stated immediately after that proof.
