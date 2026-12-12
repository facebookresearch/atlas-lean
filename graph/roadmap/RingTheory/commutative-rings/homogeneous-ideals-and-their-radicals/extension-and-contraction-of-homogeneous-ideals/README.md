# Extension and contraction of homogeneous ideals

A degree-preserving map carries a homogeneous left ideal to a set of elements in the target. Extending the ideal means closing that set under addition and left multiplication in the target. In the opposite direction, contraction is simply a preimage. The containment test relates the two operations, and explains why the ideals being compared live in different semirings.

## Along one graded map

- [Extending a homogeneous left ideal](extension.md)
- [Contracting a homogeneous left ideal](contraction.md)
- [Containment under extension and contraction](containment-adjunction.md)
- [Contraction preserves elementwise primality](contraction-of-a-prime.md)

## Along a composite

- [Two successive extensions equal extension along the composite](successive-extensions.md)
- [The irrelevant-ideal containment is stable under composition](irrelevant-ideals-under-composition.md)

## Related results

- [The irrelevant ideal of a graded semiring](https://github.com/facebookresearch/atlas-lean/blob/756084124bba2c6a555d837046908f321601849d/graph/roadmap/RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/irrelevant-ideal.md)
- [Testing membership in a homogeneous ideal by degree](https://github.com/facebookresearch/atlas-lean/blob/756084124bba2c6a555d837046908f321601849d/graph/roadmap/RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/componentwise-membership.md)
- [Degree-preserving maps commute with extracting components](https://github.com/facebookresearch/atlas-lean/blob/dd4aacdd89c3b2b7af097ad50994e9a4038fcf97/graph/roadmap/Algebra/graded-structures/homogeneous-products-and-degree-zero-projection/mapping-a-component.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, §1, p. 3, paragraph before Exercise (1.5), for the definitions of ordinary ideal extension and contraction in commutative rings only.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [maps of homogeneous ideals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Homogeneous/Maps.lean#L21-L89) and [composition for irrelevant ideals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Homogeneous/Maps.lean#L93-L107).
