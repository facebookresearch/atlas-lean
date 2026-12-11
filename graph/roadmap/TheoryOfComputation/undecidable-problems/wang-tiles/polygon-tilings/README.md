# Tiling with polygonal prototiles

Three simple polygons suffice for plane tiling to be co-RE-complete, whether reflections are allowed or not. Demaine and Langerman encode a Wang tile set in a wheel; its rotation selects the tile to simulate. Shurikens and staples fill the gaps between wheels.

This is not a translation-only construction. Ollinger’s earlier construction used five polyominoes with rotations; for comparison, see [tiling by translates of eight polyominoes](../translational-tiling-problems/tiling-the-plane-with-8-polyominoes-is.md). The three-polygon reduction starts instead from [the Wang tiling problem](../the-tiling-problem-is-undecidable.md).

## Tiling and its inputs

- [Tiling by polygonal prototiles](tiling-by-polygonal-prototiles.md)
- [Machine representation of a computable real number](computable-real-input.md)
- [Computable polygon input](computable-polygon-input.md)
- [Nice polygons](nice-polygons.md)

## From Wang tiles to polygons

- [Signed free Wang tiles](signed-free-wang-tiles.md)
- [From unsigned translation-only to signed free Wang tiles](unsigned-to-signed.md)
- [Turing machine simulations by Wang tiles](wang-machine-simulations.md)
- [Co-RE-hardness of unsigned Wang tiling](wang-tiling-hardness.md)
- [The wheel, shuriken and staple](wheel-shuriken-staple.md)
- [Lifting a Wang tiling to a polygon tiling](lifting-a-wang-tiling.md)
- [Angle obstructions for staples and shurikens](wheel-angle-obstructions.md)
- [Polygon tilings force a square grid of wheels](forced-wheel-grid.md)
- [Three nice polygons simulate signed Wang tiling](three-polygon-simulation.md)

## Decision problems

- [Neat carpets and extension of polygon patches](neat-carpet-tests.md)
- [Polygon tiling and connected tiling completion are in co-RE](connected-completion-in-co-re.md)
- [Tiling the plane with three polygons is co-RE-complete](three-polygon-tiling.md)
- [Two polygons tiling a given periodic target](two-polygons-periodic-target.md)
- [Tiling completion for three fixed polygons](fixed-tiles-completion.md)
- [Testing a computable number for zero](computable-zero-test.md)
- [Encoding the zero test in a pentagon](pentagon-construction.md)
- [Tiling with one computable pentagon is co-RE-hard](computable-pentagon.md)

## Sources

- Erik D. Demaine and Stefan Langerman, [“Tiling with Three Polygons Is Undecidable”](https://doi.org/10.4230/LIPIcs.SoCG.2025.39), *SoCG 2025*, LIPIcs 332, article 39, §§1–4.
