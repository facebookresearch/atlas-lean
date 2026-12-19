# The tiling problem for 44 Wang bars is undecidable

No algorithm decides whether a given set of exactly $44$ Wang bars tiles the plane.

**Theorem.** The [tiling problem for $k$ Wang bars](wang-bars-and-the-tiling-problem-for-k-wang-bars.md) is undecidable for the fixed value $k=44$. The number $44$ counts bars; their lengths and colors vary with the input.

## Depends on

- [Wang bars and the tiling problem for k Wang bars](wang-bars-and-the-tiling-problem-for-k-wang-bars.md)

## Proof depends on

- [The tiling problem is undecidable](the-tiling-problem-is-undecidable.md)

## Expansion

Section 3 of the source reduces an arbitrary finite Wang tile set $T$ to exactly $44$ bars: $16$ fixed forcing bars, $27$ bars whose lengths depend only on the number $n$ of tiles and a bound $C$ on their colors, and one content bar encoding all tiles of $T$. A complete expansion needs pages for this construction and the forcing argument that every bar tiling decomposes into the simulated Wang tiles.

The source does not discuss the degenerate inputs $n<2$, although some displayed bar lengths use $n-1$. Before applying its construction, add enough unusable Wang tiles to make $n\ge2$: give each added tile a fresh north color that occurs on no south side. Such a tile cannot occur in a valid tiling, so this preprocessing preserves tileability and gives the corrected reduction for every finite input.

## Sources

- E. Jeandel and N. Rolin, "Fixed Parameter Undecidability for Wang Tilesets", in E. Formenti (ed.), *Proceedings AUTOMATA and JAC 2012*, Electronic Proceedings in Theoretical Computer Science 90, 2012, pp. 69–85, doi:[10.4204/EPTCS.90.6](https://doi.org/10.4204/EPTCS.90.6); Section 3, especially the construction on pp. 79–82 and Theorem 3.1 on p. 82 (numbering of arXiv:1208.2769v1).
