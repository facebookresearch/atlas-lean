# Tiling the plane with three polygons is undecidable

No algorithm decides whether three given simple polygons tile the plane with rotations allowed; the problem is
co-RE-complete, two polygons already make tiling a given periodic region undecidable, and completing a partial tiling is
co-RE-complete for three fixed polygons.

**Theorem (Demaine and Langerman).** In the sense of [polygon tilings](polygon-tilings-and-computable-polygons.md):

1. The problem of tiling the plane with three given simple polygons is co-RE-complete, and in particular
   [undecidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), both when reflections are allowed and when they are forbidden. This holds when the edge lengths and
   the angles measured in degrees are given as computable numbers or as constant-size radical expressions, and also for three
   [nice polygons](polygon-tilings-and-computable-polygons.md).
2. Deciding, for two given simple polygons and a given periodic set $X \subseteq \mathbb{R}^2$, whether the two polygons
   tile $X$ is undecidable; for two nice polygons it is co-RE-complete.
3. There are three fixed simple polygons for which deciding whether a given finite set of placed tiles can be completed to
   a plane tiling is co-RE-complete.

## Remarks

The source's claims beyond the statement above. For computable polygons a single [pentagon makes tiling co-RE-hard](one-computable-pentagon-tiling-is-co-re-hard.md)
(Theorem 4.3). For any fixed axiom system there are three simple polygons for which neither tiling the plane nor failing to
tile it is provable (Corollary 1.3). The previous bound was Ollinger's five polyominoes with rotations; with translations
only, the source cites [eight polyominoes](../translational-tiling-problems/tiling-the-plane-with-8-polyominoes-is.md) as the
bound (Section 1, pp. 39:1–39:2).

## Depends on

- [Polygon tilings and computable polygons](polygon-tilings-and-computable-polygons.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Completeness of the classical Wang domino problem](../domino-problem-on-sets-of-tilings/classical-wang-domino-completeness.md), the co-RE-hardness of tiling with Wang tiles
- [Wang tiles reduce to signed free Wang tiles used with rotations](wang-tiles-reduce-to-signed-free-wang-tiles.md), to pass to signed tiles
- [Three nice polygons simulate signed free Wang tiles](three-nice-polygons-simulate-wang-tiles.md), the reduction to three polygons
- [Tiling the plane with computable polygons is in co-RE](tiling-by-computable-polygons-is-in-co-re.md), for membership in item 1
- [Tiling a periodic region with two polygons is co-RE-hard](two-polygons-tiling-a-periodic-set.md), the hardness half of item 2
- [Many-one reducibility is transitive](../../../degrees-and-hierarchies/many-one-reducible-trans.md), to compose the reductions
- [The halting problem is recognizable by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md), so that its complement is a co-RE set
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md), to pass from co-RE-hardness to undecidability
- [Decidability by multi-stack machines is closed under complement](../../../computability/decidable-and-recognizable-predicates/not.md), for the same step
- [The halting problem is undecidable by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md), for the same step

## Expansion

A good expansion adds, each from a source that proves it, pages for: membership in co-RE of tiling a given periodic set
with finitely many polygons; the property that the construction of three polygons from Wang tiles carries placed Wang tiles
to placed copies of the wheel with the same completions; a fixed set of Wang tiles whose completion problem is co-RE-hard,
such as Robinson's 36 tiles; and membership in co-RE of completing an arbitrary finite set of placed tiles, beyond the
connected patches.

## Sources

- E. D. Demaine and S. Langerman, "Tiling with three polygons is undecidable", in *41st International Symposium on Computational Geometry (SoCG 2025)*, LIPIcs 332, paper 39, 2025, doi:[10.4230/LIPIcs.SoCG.2025.39](https://doi.org/10.4230/LIPIcs.SoCG.2025.39) (CC BY 4.0, read first-hand): the abstract (p. 39:1), Theorem 1.1, Corollaries 1.2 and 1.4 and Corollary 1.6 with the paragraph before it (Section 1, pp. 39:2–39:3), and Corollaries 3.7, 3.8 and 3.9 with Theorem 3.6 (Section 3.5, pp. 39:9–39:10); Corollary 1.3, Theorem 4.3 and Section 1 (pp. 39:1–39:2 and 39:11–39:12) for the remarks.
