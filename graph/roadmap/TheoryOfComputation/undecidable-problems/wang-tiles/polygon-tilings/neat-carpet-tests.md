# Neat carpets and extension of polygon patches

A carpet is a topological disk glued from finitely many tiles, laid out in the plane with full angle $2\pi$ at interior vertices; different tiles may overlap in this layout. A patch is a carpet whose layout does not overlap itself. A carpet is neat within radius $r$ if every vertex at distance less than $r$ from the origin has a full interior angle or is a boundary vertex with contiguous incident angles totaling $\pi$.

The co-RE algorithm tests for carpets neat on disks of increasing radius. The steps to separate are the combinatorial gluing and local tests, the bounds from patches, and the extension from arbitrarily large disks to the plane, retaining the prescribed patch in the completion problem.

## Depends on

- [Tiling by polygonal prototiles](tiling-by-polygonal-prototiles.md)
- [Computable polygon input](computable-polygon-input.md)
- [Co-recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

## Proof depends on

None.

## Sources

- Erik D. Demaine and Stefan Langerman, [“Tiling with Three Polygons Is Undecidable”](https://doi.org/10.4230/LIPIcs.SoCG.2025.39), *SoCG 2025*, LIPIcs 332, article 39, §4.2, Lemmas 4.4–4.10, the Extension Theorem 4.11 and Lemma 4.12, pp. 39:12–15.
