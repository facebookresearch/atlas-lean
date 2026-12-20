# Two polygons tiling a given periodic target

Given two simple-polygon prototiles and a periodic subset of the plane, it is undecidable whether they tile that subset. For two nice polygons, Demaine and Langerman state the problem is co-RE-complete.

The target, not the sought tiling, is periodic. In the construction it is the region left for wheels and staples after the periodic arrangement of shurikens has been removed.

## Expansion

Separate the periodic arrangement of shurikens in §3.5 from the equivalence between tiling its complement and tiling the whole plane with all three shapes.

## Depends on

- [Tiling by polygonal prototiles](tiling-by-polygonal-prototiles.md)
- [Nice polygons](nice-polygons.md)
- [Co-recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Tiling the plane with three polygons is co-RE-complete](three-polygon-tiling.md)
- [Polygon tilings force a square grid of wheels](forced-wheel-grid.md)

## Sources

- Erik D. Demaine and Stefan Langerman, [“Tiling with Three Polygons Is Undecidable”](https://doi.org/10.4230/LIPIcs.SoCG.2025.39), *SoCG 2025*, LIPIcs 332, article 39, §1, “Periodic Target” and Corollary 1.2, p. 39:2, and §3.5, Corollary 3.8 and its preceding paragraph, p. 39:10.
