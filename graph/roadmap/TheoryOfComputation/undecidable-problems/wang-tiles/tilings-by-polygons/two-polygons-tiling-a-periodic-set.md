# Tiling a periodic region with two polygons is co-RE-hard

Whether two given nice polygons tile a given periodic region of the plane is co-RE-hard, and so undecidable.

**Theorem (Demaine and Langerman).** Deciding, for two given [nice polygons](polygon-tilings-and-computable-polygons.md)
and a given periodic set $X \subseteq \mathbb{R}^2$, whether the two polygons
[tile](polygon-tilings-and-computable-polygons.md) $X$ is co-RE-hard, and so [undecidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), both when reflections are
allowed and when they are forbidden.

## Remarks

The source's claims beyond the statement above. It states that the problem is co-RE-complete (Corollary 3.8, p. 39:10),
without a proof of membership, and that it is undecidable for two simple polygons (Corollary 1.2, p. 39:2). Greenfeld and
Tao proved [translational tiling of a given periodic set](../translational-tiling-problems/translational-monotiling-of-periodic-subsets-of.md)
undecidable for a single disconnected polyhypercube when the dimension is part of the input. Removing the periodically
placed tile from Ollinger's five-polyomino construction, and from Yang and Zhang's eight-polyomino construction with
translations only, gives the same kind of result with four and with seven tiles (Section 1, p. 39:2).

## Depends on

- [Polygon tilings and computable polygons](polygon-tilings-and-computable-polygons.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Completeness of the classical Wang domino problem](../domino-problem-on-sets-of-tilings/classical-wang-domino-completeness.md), the co-RE-hardness of tiling with Wang tiles
- [Wang tiles reduce to signed free Wang tiles used with rotations](wang-tiles-reduce-to-signed-free-wang-tiles.md), to pass to signed tiles
- [Three nice polygons simulate signed free Wang tiles](three-nice-polygons-simulate-wang-tiles.md), the reduction to three polygons
- [Many-one reducibility is transitive](../../../degrees-and-hierarchies/many-one-reducible-trans.md), to compose the reductions
- [The halting problem is recognizable by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md), so that its complement is a co-RE set
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md), to pass from co-RE-hardness to undecidability
- [Decidability by multi-stack machines is closed under complement](../../../computability/decidable-and-recognizable-predicates/not.md), for the same step
- [The halting problem is undecidable by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md), for the same step

## Expansion

A good expansion links a page, from a source that proves it, stating that in the construction of three polygons from Wang
tiles the copies of the shuriken fill one periodic set $X$, computable from the Wang tiles, whose complement the wheel and
the staple tile exactly when the Wang tiles tile the plane by rotated copies (Section 3.5, before Corollary 3.8, p. 39:10).

## Sources

- E. D. Demaine and S. Langerman, "Tiling with three polygons is undecidable", in *41st International Symposium on Computational Geometry (SoCG 2025)*, LIPIcs 332, paper 39, 2025, doi:[10.4230/LIPIcs.SoCG.2025.39](https://doi.org/10.4230/LIPIcs.SoCG.2025.39) (CC BY 4.0, read first-hand): the paragraph before Corollary 3.8 and Corollary 3.8 (Section 3.5, p. 39:10), with Lemma 3.5 (pp. 39:8–39:9); Corollary 1.2 with the paragraph before it (Section 1, p. 39:2) for the remarks.
