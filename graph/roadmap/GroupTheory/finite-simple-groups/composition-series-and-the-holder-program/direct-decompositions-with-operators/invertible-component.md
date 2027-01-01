# An invertible component of the identity

Let $A$ be a group and $X$ a finite nontrivial $A$-group with no internal direct decomposition into
two nontrivial admissible subgroups. Let $f_1,\ldots,f_n$ be endomorphisms of $X$ commuting with all operators
and all inner automorphisms, with $n\ge 1$. Suppose every element of $f_i(X)$ commutes with every element
of $f_j(X)$ whenever $i\ne j$. Assume that for every $x\in X$,

$$
f_1(x)\cdots f_n(x)=x.
$$

Then at least one $f_i$ is an admissible automorphism of $X$.

## Depends on

- [Group with operators](../group-with-operators.md)
- [Admissible subgroup of a group with operators](../admissible-subgroup.md)
- [Recognition of a group as the direct product of two normal subgroups](../../../group-basics/products-and-standard-examples/internal-direct-product-criterion.md)
- [Equivariant monoid homomorphism](../admissible-homomorphism.md)
- [Conjugation homomorphism from a group to its automorphism group](../../../automorphisms/inner-automorphisms-and-characteristic-subgroups/conjugation-homomorphism-to-the-automorphism-group.md)
- [The image of a group homomorphism is a subgroup](../../../group-basics/homomorphism-image-subgroup.md)
- [Automorphism group](../../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md)

## Proof depends on

- [Fitting’s lemma for an indecomposable group with operators](fitting-with-operators.md)
- [Inverse of an equivariant monoid isomorphism](inverse-equivariant-monoid-map.md)
- [A homomorphism from a group is injective if and only if its kernel is trivial](../../../group-basics/homomorphisms-and-isomorphism-theorems/injective-iff-trivial-kernel.md)

## Expansion

The targets are closure of admissible normal endomorphisms under pointwise products when their images
commute elementwise, and the two-component criterion: if $a,b$ are admissible normal endomorphisms of
$X$ with $a(x)b(x)=x$ for all $x$ and $a$ is nilpotent under composition, then $b$ is an automorphism.

## Sources

- The result is derived here. For actions and equivariant maps only: the mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`MulDistribMulAction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Defs.lean#L626) and [`MulDistribMulActionHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Hom.lean#L603).
