# Fitting’s lemma for an indecomposable group with operators

Let $A$ be a group. Call an $A$-group $X$ *$A$-indecomposable* if $X\ne 1$ and it is not an internal direct product of two
nontrivial $A$-invariant subgroups. Let $X$ be a finite $A$-indecomposable group, and let $f$ be an
endomorphism of $X$ commuting with the action of $A$ and with all inner automorphisms of $X$.

Then $f$ is either an admissible automorphism of $X$ or nilpotent, but not both. Here nilpotence means that
for some positive integer $n$ the $n$-fold iterate $f^n$ sends every element to the identity.

## Depends on

- [Group with operators](../group-with-operators.md)
- [Admissible subgroup of a group with operators](../admissible-subgroup.md)
- [Recognition of a group as the direct product of two normal subgroups](../../../group-basics/products-and-standard-examples/internal-direct-product-criterion.md)
- [Equivariant monoid homomorphism](../admissible-homomorphism.md)
- [Conjugation homomorphism from a group to its automorphism group](../../../automorphisms/inner-automorphisms-and-characteristic-subgroups/conjugation-homomorphism-to-the-automorphism-group.md)
- [Automorphism group](../../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md)

## Proof depends on

- [Kernel of a homomorphism from a group](../../../group-basics/group-homomorphism-kernel.md)
- [The image of a group homomorphism is a subgroup](../../../group-basics/homomorphism-image-subgroup.md)
- [A homomorphism from a group is injective if and only if its kernel is trivial](../../../group-basics/homomorphisms-and-isomorphism-theorems/injective-iff-trivial-kernel.md)
- [Inverse of an equivariant monoid isomorphism](inverse-equivariant-monoid-map.md)

## Expansion

Separate stabilization of the images of successive powers from the internal decomposition by the kernel and image
of a sufficiently high power. Check invariance of both subgroups under the operators as well as conjugation.

## Sources

- The result is derived here. For actions and equivariant maps only: the mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`MulDistribMulAction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Defs.lean#L626) and [`MulDistribMulActionHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Hom.lean#L603).
