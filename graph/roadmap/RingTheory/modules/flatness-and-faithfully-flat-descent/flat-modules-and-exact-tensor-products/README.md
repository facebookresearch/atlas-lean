# Flat modules and exact tensor products

## Flatness under module constructions

- [Faithfully flat module](faithfully-flat-module.md)
- [Faithful flatness tested on nonzero modules](faithful-flatness-and-nonzero-modules.md)
- [Flatness of a direct sum is tested on its summands](flatness-of-a-direct-sum.md)
- [A faithfully flat summand suffices in a direct sum of flat modules](a-faithfully-flat-summand.md)
- [Projective semimodules are flat](projective-semimodules-are-flat.md)
- [Free semimodules are flat](module-flat-of-free.md)
- [Nonzero free modules are faithfully flat](nonzero-free-modules-are-faithfully-flat.md)
- [Flatness of a tensor product with scalars acting on the first factor](flatness-of-a-tensor-product.md)
- [Detecting whether the right tensor factor is nonzero](nonzero-right-tensor-factor.md)
- [The tensor product of two faithfully flat modules](tensoring-two-faithfully-flat-modules.md)
- [Flatness after extension of scalars](flatness-after-extending-scalars.md)
- [Faithful flatness after extension of scalars](faithful-flatness-after-extending-scalars.md)
- [Flatness after restriction of scalars](flatness-after-restricting-scalars.md)
- [Faithful flatness after restriction of scalars](faithful-flatness-after-restricting-scalars.md)

## Flat ring maps

- [Flatness of a ring homomorphism](flat-ring-homomorphism.md)
- [Tensoring a flat algebra map on the left](tensoring-a-flat-map-on-the-left.md)
- [Flatness under precomposition by a bijective ring map](precomposition-by-a-ring-isomorphism.md)

## Further flatness results

- [Fibrewise criterion of flatness for algebras](flat-of-flat-of-flat-fiber.md)
- [Fibrewise criterion of flatness, Noetherian case](flat-and-flat-of-flat-of-flat-quotient-m.md)
- [Kernels of surjections between flat modules](kernel-of-surjective.md)
- [Ideal criterion for flatness of a module over a commutative ring](flatness-ideal-criterion.md)
- [Tensoring with a flat module preserves exactness](tensor-with-a-flat-module-preserves-exactness.md)

## Relations and finite free factorizations

The equational criterion tests flatness by triviality of finite linear relations. The factorization criteria express relations as kernel vectors of maps from free modules. For the tensor and ideal formulations, see [Tensoring with a flat module preserves exactness](tensor-with-a-flat-module-preserves-exactness.md) and [Ideal criterion for flatness of a module over a commutative ring](flatness-ideal-criterion.md).

- [Trivial linear relation in a module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/EquationalCriterion.lean#L74 "Module.IsTrivialRelation")
- [Flatness is detected by finite linear relations](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/EquationalCriterion.lean#L168 "Module.Flat.iff_forall_isTrivialRelation")
- [Testing flatness by a factorization that kills one kernel vector](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/EquationalCriterion.lean#L196 "Module.Flat.iff_forall_exists_factorization")
- [Factoring through a finite free module while killing a prescribed image](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/EquationalCriterion.lean#L255 "Module.Flat.exists_factorization_of_comp_eq_zero_of_free")
- [Maps from finitely presented modules to flat modules factor through finite free modules](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/EquationalCriterion.lean#L269 "Module.Flat.exists_factorization_of_finitePresentation")
- [A finitely presented flat module is projective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/EquationalCriterion.lean#L286 "Module.Flat.projective_of_finitePresentation")

## Faithfully flat base change

- [What faithfully flat base change detects](faithfully-flat-detection-and-descent/README.md)
