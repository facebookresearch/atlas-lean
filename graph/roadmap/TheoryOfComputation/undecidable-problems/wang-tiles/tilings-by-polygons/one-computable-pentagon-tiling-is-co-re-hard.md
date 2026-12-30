# Tiling the plane with one computable pentagon is co-RE-hard

When polygons are given only through programs approximating their angles and edge lengths, deciding whether a single
pentagon tiles the plane is already co-RE-hard.

**Theorem (Demaine and Langerman).** The tiling problem for a single
[computable](polygon-tilings-and-computable-polygons.md) pentagon, in the variant in which every isometry is allowed,
reflections included, is [co-RE-hard](polygon-tilings-and-computable-polygons.md), and so
[undecidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md). Here a pentagon may have a
straight angle, an interior angle of $180^\circ$.

## Remarks

The source's claims beyond the statement above. The source calls the theorem unsatisfying because its
hardness comes from the weak representation of the input rather than from tiling (Section 4.1, p. 39:12). For exactly given
polygons, such as [nice polygons](polygon-tilings-and-computable-polygons.md), it leaves open whether one or two polygons can
make tiling undecidable (Section 1, p. 39:2), while [three polygons suffice](three-polygon-tiling-is-undecidable.md).

## Depends on

- [Polygon tilings and computable polygons](polygon-tilings-and-computable-polygons.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Testing a computable number for zero is co-RE-hard](testing-a-computable-number-for-zero-is-co-re-hard.md), the problem reduced from
- [Many-one reducibility is transitive](../../../degrees-and-hierarchies/many-one-reducible-trans.md), to compose the reductions
- [The halting problem is recognizable by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md), so that its complement is a co-RE set
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md), to pass from co-RE-hardness to undecidability
- [Decidability by multi-stack machines is closed under complement](../../../computability/decidable-and-recognizable-predicates/not.md), for the same step
- [The halting problem is undecidable by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md), for the same step

## Expansion

A good expansion links a page, from a source that proves it, for a quadrilateral and a side, given explicitly or by a
precise genericity condition, such that gluing to that side the isosceles triangle with apex angle $180^\circ - r/100$
gives a pentagon, depending computably on $r \in [0, 1]$, that tiles the plane, with every isometry allowed, exactly when
$r = 0$.

## Sources

- E. D. Demaine and S. Langerman, "Tiling with three polygons is undecidable", in *41st International Symposium on Computational Geometry (SoCG 2025)*, LIPIcs 332, paper 39, 2025, doi:[10.4230/LIPIcs.SoCG.2025.39](https://doi.org/10.4230/LIPIcs.SoCG.2025.39) (CC BY 4.0, read first-hand): Theorem 4.3 and its proof, with the preceding remark on testing computable numbers for zero (Section 4.1, pp. 39:11–39:12), and tilings by isometric copies of the prototiles (Section 1, p. 39:1); Section 1 (p. 39:2) for the open cases.
