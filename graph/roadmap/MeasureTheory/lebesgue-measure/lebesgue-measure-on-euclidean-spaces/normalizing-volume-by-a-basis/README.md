# Normalizing volume by a basis

In a real normed vector space with its Borel σ-algebra, let $b$ be a finite basis. The additive Haar measure normalized by $b$ gives mass one to its parallelepiped, the image of the coordinate unit cube under the basis map.

## Idea

Translation invariance does not determine the unit of volume. Assigning the basis cell mass one specifies that unit without first choosing an inner product.

## Statements

- [A basis parallelepiped has unit mass](a-basis-parallelepiped-has-unit-mass.md) — `Module.Basis.addHaar_self`.

## In Mathlib

- [`Orientation.measure_orthonormalBasis`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.lean#L57 "Orientation.measure_orthonormalBasis"): unit mass for an orthonormal parallelepiped.
- [`MeasureTheory.addHaarMeasure_eq_volume_pi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L117 "MeasureTheory.addHaarMeasure_eq_volume_pi"): normalization by the standard cube gives Lebesgue measure.
