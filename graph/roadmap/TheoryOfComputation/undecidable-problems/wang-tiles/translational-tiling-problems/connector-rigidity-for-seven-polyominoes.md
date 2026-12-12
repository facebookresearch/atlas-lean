# Connector rigidity for the seven-polyomino system

Every tiling by the seven-polyomino system has a rigid lattice of connectors, and each gap between neighbouring connectors selects one simulated Wang tile.

**Lemma.** Let $W$ have $n$ Wang tiles and $m$ edge colours, put $t=\lceil\log_2 m\rceil$, and let $P(W)$ be its [seven-polyomino system](seven-polyomino-interlacing-construction.md). In every translational tiling of the plane by $P(W)$, a connector occurs; the connectors form the rigid staggered lattice described in Section 2.3 of the source. Two horizontally neighbouring connectors are exactly $2t+1$ encoder segments apart. Between them there are exactly $n$ possible placements of the encoder, one for each Wang tile in $W$.

The connector is forced no matter which member of $P(W)$ first appears. Its matching bumps and dents then force the horizontal distance between neighbouring connectors. Connectors placed above and below an encoder's structural segment propagate this pattern over the whole plane.

## Depends on

- [Seven-polyomino interlacing construction](seven-polyomino-interlacing-construction.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)

## Sources

- Chao Yang and Zhujun Zhang, "Translational aperiodic sets of 7 polyominoes", *Science China Mathematics*, 2026 (published online), doi:[10.1007/s11425-025-2593-4](https://doi.org/10.1007/s11425-025-2593-4); numbering of arXiv:2412.17382v1 ([arXiv](https://arxiv.org/abs/2412.17382v1)): Section 2.3, from “The connector must be used” through “Forming the rigid tiling pattern”, Figures 9–13.
