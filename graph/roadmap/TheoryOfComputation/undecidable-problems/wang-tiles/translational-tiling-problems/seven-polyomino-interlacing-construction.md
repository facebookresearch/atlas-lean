# Seven-polyomino interlacing construction

Every finite Wang tile set is encoded in a set of seven connected polyominoes: one interlacing encoder and six auxiliary polyominoes.

**Definition.** Let $W$ be an instance of Wang's domino problem with $n$ Wang tiles and $m$ edge colours, and put $t=\lceil\log_2 m\rceil$. The *seven-polyomino system* $P(W)$ is the set constructed by Yang and Zhang from $10\times10$ functional squares and matching pairs of bumps and dents. Its members are the encoder, the left and right linkers, the $A$- and $B$-fillers, the connector, and the tiny filler. All seven are connected polyominoes.

The encoder interlaces the $n$ simulated Wang tiles in a single polyomino. It has $2t+1$ segments, one structural segment and $t$ encoding segments on each side, with each segment measuring $2n\times3$ functional squares. The two complementary block types $l$ and $r$ encode each edge colour as a binary word. The six auxiliary polyominoes enforce the positions of encoders and match equal binary words in a translational tiling; rotations and reflections are not allowed.

## Depends on

- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)

## Sources

- Chao Yang and Zhujun Zhang, "Translational aperiodic sets of 7 polyominoes", *Science China Mathematics*, 2026 (published online), doi:[10.1007/s11425-025-2593-4](https://doi.org/10.1007/s11425-025-2593-4); numbering of arXiv:2412.17382v1 ([arXiv](https://arxiv.org/abs/2412.17382v1)): Sections 2.1–2.2 and Figures 2–8.
