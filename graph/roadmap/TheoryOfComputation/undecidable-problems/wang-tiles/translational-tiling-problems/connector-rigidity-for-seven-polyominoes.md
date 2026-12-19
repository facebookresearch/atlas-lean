# Connector rigidity for the seven-polyomino system

Every tiling by the seven-polyomino system has a rigid lattice of connectors, and each gap between neighbouring connectors selects one simulated Wang tile.

**Lemma.** Let $W$ contain $n\geq1$ Wang tiles with $m$ edge colours, put $t=\lceil\log_2 m\rceil$, and let $P(W)$ be its [seven-polyomino system](seven-polyomino-interlacing-construction.md). In every translational tiling of the plane by $P(W)$, a connector occurs. Two horizontally neighbouring connectors are exactly $2t+1$ encoder segments apart, the length of an encoder. Between them there are exactly $n$ possible placements of the encoder, one for each Wang tile in $W$. The connectors immediately north and south of that encoder lie beside its structural segment and midway between its two bounding connectors, $t$ segments horizontally from each. Iterating these forced placements gives a rigid staggered lattice of connectors throughout the plane.

## Depends on

- [Seven-polyomino interlacing construction](seven-polyomino-interlacing-construction.md)
- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)

## Sources

- Chao Yang and Zhujun Zhang, "Translational aperiodic sets of 7 polyominoes", *Science China Mathematics*, 2026 (published online), doi:[10.1007/s11425-025-2593-4](https://doi.org/10.1007/s11425-025-2593-4); numbering of arXiv:2412.17382v1 ([arXiv](https://arxiv.org/abs/2412.17382v1)): Section 2.3, from “The connector must be used” through “Forming the rigid tiling pattern”, Figures 9–13.
