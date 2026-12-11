# Detecting ring epimorphisms by restriction of scalars

For a unital map $f:R\to S$ of commutative rings, the following are equivalent:

1. $f$ is an epimorphism of commutative rings.
2. For every two $S$-modules $M,N$, every $R$-linear map $M\to N$ for the restricted actions is already $S$-linear.
3. The functor from $S$-modules to $R$-modules given by restriction along $f$ is fully faithful.

Restriction leaves the underlying additive groups and maps unchanged and makes $r\in R$ act as $f(r)$. Full faithfulness says that the induced maps on all sets of module homomorphisms are bijections.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Right cancellation and the tensor-square test for a commutative ring map](epimorphisms-and-the-tensor-square.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [Category](../../../CategoryTheory/categories-and-functors/category.md)
- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)

## Proof depends on

- [Epi algebras defined by multiplication on the tensor square](epi-algebra.md)
- [Right cancellation and the tensor-square test for a commutative ring map](epimorphisms-and-the-tensor-square.md)
- [Testing an epi algebra on pure tensors with a unit factor](tensor-unit-test.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Linear map](../../../Algebra/modules/linear-map.md)

## Expansion

The third condition uses the [restriction-of-scalars functor on modules](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/ChangeOfRings.lean#L85 "ModuleCat.restrictScalars") and [full faithfulness](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L128 "CategoryTheory.Functor.FullyFaithful"), as in Stacks Lemma 10.107.14(3).

The proof of Stacks Lemma 10.107.14 uses the universal property of the module tensor product and its two scalar actions. A complete expansion needs the bilinear factorization used there and the comparison of the left and right actions for the converse.

## Related reading

- [The universal property of the tensor product of modules](https://github.com/facebookresearch/atlas-lean/blob/45a239f9e38871428b032664cb8cdd47ba24c958/graph/roadmap/LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)
- [Restrict Scalars full of surjective](../../../Algebra/not-yet-classified/annihilator-quotient/restrict-scalars-full-of-surjective.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 08YS](https://stacks.math.columbia.edu/tag/08YS), Lemma 10.107.14 and its proof (all three conditions).
- Silvana Bazzoni and Leonid Positselski, [*Matlis Category Equivalences for a Ring Epimorphism*](https://arxiv.org/pdf/1907.04973v1), arXiv:1907.04973v1 (11 July 2019), Introduction, pp. 1–2, for the criterion in terms of restriction on left modules.
