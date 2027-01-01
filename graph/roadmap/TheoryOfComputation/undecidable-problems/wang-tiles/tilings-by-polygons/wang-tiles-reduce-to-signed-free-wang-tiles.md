# Wang tiles reduce to signed free Wang tiles used with rotations

Every finite collection of unsigned translation-only Wang tiles can be replaced, by a computable map, with a finite
collection of signed free Wang tiles whose tilings by rotated copies are the same up to a global rotation.

**Lemma (Robinson (not read; unverified); Demaine and Langerman).** There is a computable map sending each finite
collection $T$ of unsigned translation-only [Wang tiles](../wang-tiles-and-valid-tilings.md) to a finite collection $T'$ of
[signed free Wang tiles](signed-free-wang-tiles.md), together with a bijection $t \mapsto t'$ from $T$ onto $T'$, such that
the tilings of the plane by rotated copies of tiles of $T'$ are those by $T$ up to a global rotation: replacing each tile
$t$ by $t'$ turns every tiling of the plane by $T$ into a tiling by rotated copies of tiles of $T'$, and every tiling of the
plane by rotated copies of tiles of $T'$ arises in this way after a suitable rotation of the plane. In particular, $T$ tiles
the plane if and only if $T'$ tiles it by rotated copies.

Here a rotated copy of a signed free Wang tile is its image under a rotation by a multiple of a right angle, and a map
between finite data is computable as on the page on
[polygon tilings and computable polygons](polygon-tilings-and-computable-polygons.md).

## Depends on

- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [Signed free Wang tiles](signed-free-wang-tiles.md)
- [Polygon tilings and computable polygons](polygon-tilings-and-computable-polygons.md), for computable maps

## Proof depends on

None.

## Sources

- E. D. Demaine and S. Langerman, "Tiling with three polygons is undecidable", in *41st International Symposium on Computational Geometry (SoCG 2025)*, LIPIcs 332, paper 39, 2025, doi:[10.4230/LIPIcs.SoCG.2025.39](https://doi.org/10.4230/LIPIcs.SoCG.2025.39) (CC BY 4.0, read first-hand): Lemma 2.2 with Figure 1 (Section 2, pp. 39:3–39:4), in its case of rotated copies, where the source credits the lemma to Robinson (p. 39:3).
- R. M. Robinson, *Undecidability and nonperiodicity for tilings of the plane*, Inventiones Mathematicae 12(3):177–209, 1971, p. 179 (not read; unverified).
