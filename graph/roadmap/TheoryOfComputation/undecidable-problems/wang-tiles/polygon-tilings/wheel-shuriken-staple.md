# The wheel, shuriken and staple

The input is a set of $n$ signed Wang tiles. The construction takes $n$ odd and at least five, duplicating tiles as necessary. Tile $i$ has its north, east, south and west glues encoded on sides $i$, $n+i$, $2n+i$ and $3n+i$ of a regular $4n$-gon. Bumps and notches on these sides form the *wheel*. A *shuriken* has four concave chains with notches; a *staple* fills the gap between a notch and either of the two bit shapes on the wheel.

The geometric data to expand are the binary glue profiles, the polygon boundaries and the edge lengths that give the three shapes their prescribed fit.

## Depends on

- [Signed free Wang tiles](signed-free-wang-tiles.md)
- [Tiling by polygonal prototiles](tiling-by-polygonal-prototiles.md)
- [Nice polygons](nice-polygons.md)

## Proof depends on

None.

## Sources

- Erik D. Demaine and Stefan Langerman, [“Tiling with Three Polygons Is Undecidable”](https://doi.org/10.4230/LIPIcs.SoCG.2025.39), *SoCG 2025*, LIPIcs 332, article 39, §§3.1–3.3, Figures 2–5 and Table 1, pp. 39:4–8.
