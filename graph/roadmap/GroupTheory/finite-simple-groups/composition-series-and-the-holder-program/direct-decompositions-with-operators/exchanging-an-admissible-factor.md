# Exchange of an admissible direct factor

Let $A$ be a group acting by automorphisms on a finite group $G$. Call an $A$-group $X$ *$A$-indecomposable* if $X\ne 1$ and it is not an internal direct product of two
nontrivial $A$-invariant subgroups.
Suppose $G$ has two internal direct decompositions

$$
G=G_1\times\cdots\times G_s=H_1\times\cdots\times H_t
$$

into admissible $A$-indecomposable subgroups, with the induced actions. An admissible isomorphism is a group
isomorphism commuting with the operators. The empty product is the trivial group.

Fix $1\le i\le s$. Let $p_i$ and $q_j$ denote the projections of $G$ onto $G_i$ and $H_j$, respectively,
viewed as endomorphisms. There is an index $1\le j\le t$ such that $q_j$ restricts to an admissible
isomorphism $G_i\to H_j$, $p_i$ restricts to an admissible isomorphism $H_j\to G_i$, and

$$
G=G_i\times\prod_{k\ne j} H_k
$$

as an internal direct product.

## Depends on

- [Group with operators](../group-with-operators.md)
- [Admissible subgroup of a group with operators](../admissible-subgroup.md)
- [Recognition of a group as the direct product of two normal subgroups](../../../group-basics/products-and-standard-examples/internal-direct-product-criterion.md)
- [Recognition of a finite internal direct product](../../../group-basics/products-and-standard-examples/recognizing-a-finite-internal-direct-product.md)
- [Equivariant monoid homomorphism](../admissible-homomorphism.md)
- [Isomorphism of groups](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [Projections onto admissible direct factors](admissible-projections.md)
- [An invertible component of the identity](invertible-component.md)
- [Fitting’s lemma for an indecomposable group with operators](fitting-with-operators.md)
- [Inverse of an equivariant monoid isomorphism](inverse-equivariant-monoid-map.md)
- [Kernel of a homomorphism from a group](../../../group-basics/group-homomorphism-kernel.md)
- [Normal subgroup](../../../group-basics/normal-subgroup.md)

## Expansion

The statements to formalise are the existence of an index $j$ for which both restricted projections are
admissible isomorphisms, and the common-complement property: for such a $j$, the product of the other
$H_k$ is an internal direct complement to both $G_i$ and $H_j$.

## Sources

- The result is derived here. For actions and equivariant maps only: the mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`MulDistribMulAction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Defs.lean#L626) and [`MulDistribMulActionHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Hom.lean#L603).
