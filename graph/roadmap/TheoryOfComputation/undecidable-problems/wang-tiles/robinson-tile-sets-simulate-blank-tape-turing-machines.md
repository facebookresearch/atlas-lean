# Robinson tile sets simulate blank-tape Turing machines

For every deterministic single-tape Turing machine $M$, one can effectively construct a finite Wang tile set $T_M$
that admits a valid tiling of the plane if and only if the run of $M$ from its all-blank initial configuration never
halts. The construction extends Robinson's aperiodic tiles: its valid tilings carry red-edged square frames of
unbounded order, with two frames either nested or disjoint, and the number of unobstructed working rows and columns
inside the frames grows without bound. Tile decorations make those rows and columns carry the blank initial
configuration and successive configurations of $M$; a halting configuration has no valid continuation.

## Depends on

- [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)
- [Halting on an input](../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/halts-on.md)

## Sources

- R. M. Robinson, "Undecidability and nonperiodicity for tilings of the plane", *Inventiones Mathematicae*
  12:177–209, 1971, doi:10.1007/BF01418780: Section 7, pp. 201–205, for the nested-square scaffold and
  the conversion from a seeded computation tiling to an unseeded tiling of the plane.
- N. Chandgotia, "A tiling problem", Sections 3–4, pp. 3–14: an exposition of Robinson's construction, including
  the red-edged squares, working rows and columns, and the blank-tape simulation.
