# Tiling the plane with three polygons is co-RE-complete

Given three simple-polygon prototiles, deciding whether they tile the plane is co-RE-complete, and hence undecidable. This holds when the edge lengths and the angles **in degrees** are specified by computable numbers, and also when they are specified by constant-size radical expressions. The problem is co-RE-complete even for three nice polygons. In the hardness construction, the polygons have angles that are rational multiples of $\pi$ and edge lengths given by constant-size radical expressions.

Rotations of the polygons are allowed. The result holds both with reflections and without them.

## Depends on

- [Tiling by polygonal prototiles](tiling-by-polygonal-prototiles.md)
- [Computable polygon input](computable-polygon-input.md)
- [Nice polygons](nice-polygons.md)
- [Co-recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Co-RE-hardness of unsigned Wang tiling](wang-tiling-hardness.md)
- [From unsigned translation-only to signed free Wang tiles](unsigned-to-signed.md)
- [Three nice polygons simulate signed Wang tiling](three-polygon-simulation.md)
- [Polygon tiling and connected tiling completion are in co-RE](connected-completion-in-co-re.md)

## Sources

- Erik D. Demaine and Stefan Langerman, [“Tiling with Three Polygons Is Undecidable”](https://doi.org/10.4230/LIPIcs.SoCG.2025.39), *SoCG 2025*, LIPIcs 332, article 39, abstract, Theorem 1.1, Corollary 1.6 and its preceding paragraph, pp. 39:1–3, and Corollary 3.7, p. 39:10.
