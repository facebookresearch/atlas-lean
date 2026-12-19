# Polygon tiling and connected tiling completion are in co-RE

Let $T$ be a finite set of computable polygon prototiles. With no tiles preplaced, deciding whether $T$ tiles the plane is in co-RE. Given instead a finite connected patch $P$ of tiles from $T$, deciding whether $P$ extends to a tiling of the plane is also in co-RE. A patch is a topological disk glued from finitely many tiles whose layout in the plane does not overlap itself.

## Depends on

- [Tiling by polygonal prototiles](tiling-by-polygonal-prototiles.md)
- [Computable polygon input](computable-polygon-input.md)
- [Carpets and patches of polygonal tiles](polygon-patches.md)
- [Co-recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

## Proof depends on

- [Neat carpets and extension of polygon patches](neat-carpet-tests.md)
- [Finite disjunctions and enumerable conjunctions of co-RE problems](co-re-closure.md)

## Sources

- Erik D. Demaine and Stefan Langerman, [“Tiling with Three Polygons Is Undecidable”](https://doi.org/10.4230/LIPIcs.SoCG.2025.39), *SoCG 2025*, LIPIcs 332, article 39, §1, Theorem 1.5, p. 39:3, and §4.2, Theorem 4.13 (patch formulation), p. 39:15.
