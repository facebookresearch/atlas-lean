# Augmentability of a finite region by polyominoes

Let $\Gamma\subseteq\mathbb Z^2$ be finite, and let $\mathcal T$ be a finite set of tiles. In Yang's convention, each tile is a nonempty finite subset of $\mathbb Z^2$ whose union of closed unit squares is simply connected. This specializes the planar convention on the linked [translational-tiling page](translational-tilings-by-finitely-many-tiles.md): Yang excludes polyominoes with holes and permits only translation vectors in $\mathbb Z^2$, while that page's general planar definition allows any edge-connected polyomino and translation vectors in $\mathbb R^2$. A $\mathcal T$-tiling is a partition into integer translates of members of $\mathcal T$; rotations and reflections are not allowed.

The region $\Gamma$ is *augmentable by* $\mathcal T$ when there is a finite region $\Gamma'\supseteq\Gamma$ whose union of unit squares is simply connected and such that both the added part $\Gamma'\setminus\Gamma$ and the enlarged region $\Gamma'$ admit $\mathcal T$-tilings. Thus the same tileset tiles the added cells and the final region; $\Gamma$ itself need not be tileable or simply connected. The empty added part has the empty tiling.

The source writes $\Gamma'\supset\Gamma$. The non-strict reading above is fixed by its later statement that every tileable simply connected region is augmentable, using $\Gamma'=\Gamma$. No strict-containment variant is asserted here: the source's one-sentence fixed-region sketch does not separately establish that variant.

## Depends on

- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)

## Remarks

The source's claims beyond the statement above. “Any augmentable region $\Gamma$ by the (horizontal and vertical) dominoes must necessarily be balanced, i.e., has the same number of black and white squares when the plane is colored as a checkerboard” (Section 1, p. 2 of the author manuscript). “Korn showed that this is not sufficient” (the following sentence, Section 1, p. 2).

## Sources

- Jed Yang, "Rectangular tileability and complementary tileability are undecidable", *European Journal of Combinatorics* 41 (2014), pp. 20–34, doi:[10.1016/j.ejc.2014.03.008](https://doi.org/10.1016/j.ejc.2014.03.008). Locators use the author manuscript, arXiv:1212.3380v1: Section 2, pp. 2–3 (regions, simply connected tiles and translational tilings); Section 6, pp. 8–9 (augmentability and its decision problem); Section 7.6, p. 12 (tileable regions are augmentable); and Section 1, p. 2 (the domino-balance remarks).
