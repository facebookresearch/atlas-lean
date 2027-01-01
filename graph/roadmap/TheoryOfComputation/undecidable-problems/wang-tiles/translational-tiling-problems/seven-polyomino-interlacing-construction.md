# Seven-polyomino interlacing construction

A nonempty finite Wang tile set is encoded in a set of seven connected polyominoes: one interlacing encoder and six auxiliary polyominoes.

**Definition.** Let $W$ contain $n\geq1$ Wang tiles with $m$ edge colours, and put $t=\lceil\log_2 m\rceil$. The *seven-polyomino system* $P(W)$ is built from $10\times10$ functional squares using the exact finite cell patterns in Figures 2–8 of the source. The blocks $l$ and $r$ have identically shaped vacant regions in the left and right halves of a functional square; $L$ and $R$ are their respective complements. The pairs $Y^+,y^+$ and $Y^-,y^-$ carry matching north and south bumps and dents, while each of $X,x$, $A,a$, and $B,b$ is a uniquely matching horizontal pair.

The encoder is a $2n(2t+1)\times3$ array of functional blocks, divided into $2t+1$ segments of size $2n\times3$: one structural segment in the middle, $t$ encoding segments to its left, and $t$ to its right. Binary words in $l$ and $r$ encode edge colours. The northern and southern sides of the left encoding segments record the northwest and southwest colours of each Wang tile; those of the right segments record its northeast and southeast colours. Along the encoder's north and south boundaries, blocks $Y^+$ and $Y^-$ respectively alternate with $l$, $r$, or ordinary functional squares. The middle of its west boundary carries $a$, and the middle of its east boundary carries $B$.

The other six members of $P(W)$ are as follows. The $L$-linker and $R$-linker each have a $2n\times3$ main body with $y^-$, $y^+$, $x$, and $X$ on its boundary, together with two copies of $L$ or two copies of $R$, respectively, attached to its north and south sides. The $A$- and $B$-fillers are $2\times3$ arrays with $Y^+$ on the north, $Y^-$ on the south, and respectively the horizontal pair $a,A$ or $b,B$. The connector consists of two linker main bodies and a mixed filler carrying $b$ on its west and $A$ on its east, aligned on their left sides. The tiny filler is a single block $L$ (equivalently the identical standalone shape $R$). These seven finite cell sets are connected polyominoes.

## Depends on

- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)

## Sources

- Chao Yang and Zhujun Zhang, "Translational aperiodic sets of 7 polyominoes", *Science China Mathematics*, 2026 (published online), doi:[10.1007/s11425-025-2593-4](https://doi.org/10.1007/s11425-025-2593-4); numbering of arXiv:2412.17382v1 ([arXiv](https://arxiv.org/abs/2412.17382v1)): Sections 2.1–2.2 and Figures 2–8.
