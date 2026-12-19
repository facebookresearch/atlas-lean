# Complementary tileability by rectangles is decidable

There is an algorithm which, given a finite region $\Gamma \subseteq \mathbb Z^2$ and a finite set of axis-aligned rectangular polyominoes, decides whether the cofinite region $\mathbb Z^2\setminus\Gamma$ is exactly tiled by translates of those rectangles.

A rectangle is a nonempty $m\times n$ set of cells with $m,n\geq1$. A tiling is an exact partition by integer translates, without rotations unless both orientations are supplied as tiles, in the sense of [translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md). Both the finite hole $\Gamma$ and the finite tileset are input; this is the unrestricted complementary problem specialized to rectangular tiles.

**Theorem (Yang, Theorem 1.4).** Complementary tileability with rectangles is decidable.

If $\Gamma=\varnothing$, the answer is yes exactly when the tileset is nonempty, since any nonempty rectangle tiles the plane periodically. The case $\Gamma=\mathbb Z^2$ cannot occur because the input region is finite. Rectangles may be larger than the hole; the algorithm uses only their finite dimensions and does not impose an area comparison with $\Gamma$.

## Depends on

- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

For nonempty $\Gamma$, choose a finite rectangle $A$ with $\Gamma$ in its interior. There are only finitely many placements of the input rectangles that meet $A$. Exhaustively test whether some finite nonoverlapping collection of them avoids $\Gamma$ and covers every cell of $A\setminus\Gamma$; equivalently, find a finite $B\supseteq A$ and a tiling of $B\setminus\Gamma$. Any tiling of the whole complement restricts to such a local cover, so failure proves nontileability. From a successful minimal local cover, repeat the rectangles meeting each side of $A$ to tile the four outward half-strips; the four remaining quadrants are tiled periodically by rectangles. This extends the local cover to all of $\mathbb Z^2\setminus\Gamma$.

## Sources

- Jed Yang, “Rectangular tileability and complementary tileability are undecidable”, *European Journal of Combinatorics* 41 (2014), pp. 20–34, doi:[10.1016/j.ejc.2014.03.008](https://doi.org/10.1016/j.ejc.2014.03.008). Numbering of the version read, arXiv:1212.3380v1 ([arXiv](https://arxiv.org/abs/1212.3380v1)): Theorem 1.4, p. 2, and Section 4.3, proof of Theorem 1.4, p. 7; Section 2, pp. 2–3 (regions and exact translational tilings).
