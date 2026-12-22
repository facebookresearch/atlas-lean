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

- [The universal property of the tensor product of modules](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)
- [Epi algebras defined by multiplication on the tensor square](epi-algebra.md)
- [Right cancellation and the tensor-square test for a commutative ring map](epimorphisms-and-the-tensor-square.md)
- [Testing an epi algebra on pure tensors with a unit factor](tensor-unit-test.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Linear map](../../../Algebra/modules/linear-map.md)

## Expansion

- Prove that the [restriction-of-scalars functor on modules](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/ChangeOfRings.lean#L85 "ModuleCat.restrictScalars") along $f$ is [fully faithful](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L128 "CategoryTheory.Functor.FullyFaithful") if and only if every $R$-linear map between $S$-modules is $S$-linear (The Stacks Project, Lemma 10.107.14, Tag 08YS, proof).
- Prove that, for $S$-modules $M,N$, an $R$-linear map $\varphi:M\to N$ and $x\in M$, the rule $g\otimes g'\mapsto g\,\varphi(g'x)$ defines an additive map $S\otimes_R S\to N$ (used without proof in The Stacks Project, Lemma 10.107.14, Tag 08YS, proof).
- Prove that if $f$ is an epimorphism, then every $R$-linear map between $S$-modules is $S$-linear (The Stacks Project, Lemma 10.107.14, Tag 08YS, proof).
- Prove that if every $R$-linear map between $S$-modules is $S$-linear, then the left and right $S$-module structures on $S\otimes_R S$ coincide (The Stacks Project, Lemma 10.107.14, Tag 08YS, proof).
- Prove that if the left and right $S$-module structures on $S\otimes_R S$ coincide, then $s\otimes 1=1\otimes s$ in $S\otimes_R S$ for every $s\in S$ (not covered in The Stacks Project, Lemma 10.107.14, Tag 08YS).

## Related reading

- [Restrict Scalars full of surjective](../../../Algebra/not-yet-classified/annihilator-quotient/restrict-scalars-full-of-surjective.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 08YS](https://stacks.math.columbia.edu/tag/08YS), Lemma 10.107.14 and its proof (all three conditions).
- Silvana Bazzoni and Leonid Positselski, [*Matlis Category Equivalences for a Ring Epimorphism*](https://arxiv.org/pdf/1907.04973v1), arXiv:1907.04973v1 (11 July 2019), Introduction, pp. 1–2, for the criterion in terms of restriction on left modules.
