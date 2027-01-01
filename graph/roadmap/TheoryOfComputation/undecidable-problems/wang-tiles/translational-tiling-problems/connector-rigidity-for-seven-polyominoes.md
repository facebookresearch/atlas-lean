# Connector rigidity for the seven-polyomino system

Every tiling by the seven-polyomino system has a rigid lattice of connectors, and each gap between neighbouring connectors selects one simulated Wang tile.

**Lemma.** Let $W$ contain $n\geq1$ Wang tiles with $m$ edge colours, put $t=\lceil\log_2 m\rceil$, so that $t=0$ when all edges have one colour ($m=1$), and let $P(W)$ be its [seven-polyomino system](seven-polyomino-interlacing-construction.md). A *segment* is $2n$ block columns wide. In every translational tiling of the plane by $P(W)$, a connector occurs. It has two main bodies, each one segment wide, and between them, aligned on the left, a mixed filler of two block columns. The main bodies of two horizontally neighbouring connectors are separated by a gap of exactly $2t+1$ segments, the length of an encoder, so the connectors of a row repeat with period $2t+2$ segments. Between their mixed fillers stand one encoder and exactly $n-1$ fillers of two block columns, the $A$-fillers to the west of the encoder and the $B$-fillers to its east. So there are exactly $n$ possible placements of the encoder, one for each Wang tile in $W$. The connectors immediately north and south of that encoder lie beside its structural segment and midway between its two bounding connectors: a gap of $t$ segments separates their main bodies from those of each bounding connector, and they are shifted by $t+1$ segments from each. Iterating these forced placements gives a rigid staggered lattice of connectors throughout the plane.

The widths agree: the encoder has $2n(2t+1)$ block columns, the $n-1$ fillers have $2(n-1)$ and the mixed filler has $2$, together $2n(2t+2)$, one period. The source gives the two gaps, $2t+1$ and $t$ segments, as the distances between connectors.

For one colour, $t=0$, the encoder is its structural segment alone. It has no block $l$ or $r$, so neither linkers nor tiny fillers occur in a tiling, and the period is two segments. The gap of one segment between two neighbouring main bodies is filled by one main body of a connector in the next row. A longer gap would take two such bodies side by side; then no encoder fits between their connectors, although only an encoder can stand between the block $A$ of one connector and the block $b$ of the next.

## Depends on

- [Seven-polyomino interlacing construction](seven-polyomino-interlacing-construction.md)
- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)

## Sources

- Chao Yang and Zhujun Zhang, "Translational aperiodic sets of 7 polyominoes", *Science China Mathematics*, 2026 (published online), doi:[10.1007/s11425-025-2593-4](https://doi.org/10.1007/s11425-025-2593-4); numbering of arXiv:2412.17382v1 ([arXiv](https://arxiv.org/abs/2412.17382v1)): Section 2.3, from “The connector must be used” through “Forming the rigid tiling pattern”, Figures 9–13.
