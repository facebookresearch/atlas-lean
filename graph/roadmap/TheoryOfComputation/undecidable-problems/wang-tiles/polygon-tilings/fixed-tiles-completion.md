# Tiling completion for three fixed polygons

There exist three fixed simple-polygon prototiles for which deciding whether a given finite placement of tiles can be extended to a tiling of the plane is co-RE-complete, and hence undecidable. The finite placement is the input; the three prototiles do not vary with it.

## Expansion

Separate the finite preplacements encoding the simulated machine from the co-RE upper bound. Theorem 1.5 states that upper bound for a possibly empty **connected** set of preplaced tiles; Corollary 3.9 is stated for a finite partial tiling.

## Depends on

- [Tiling by polygonal prototiles](tiling-by-polygonal-prototiles.md)
- [Co-recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Turing machine simulations by Wang tiles](wang-machine-simulations.md)
- [From unsigned translation-only to signed free Wang tiles](unsigned-to-signed.md)
- [Three nice polygons simulate signed Wang tiling](three-polygon-simulation.md)
- [Polygon tiling and connected tiling completion are in co-RE](connected-completion-in-co-re.md)

## Sources

- Erik D. Demaine and Stefan Langerman, [“Tiling with Three Polygons Is Undecidable”](https://doi.org/10.4230/LIPIcs.SoCG.2025.39), *SoCG 2025*, LIPIcs 332, article 39, §1, Problem 2 and Corollary 1.4, pp. 39:2–3, and §3.5, Corollary 3.9, p. 39:10.
