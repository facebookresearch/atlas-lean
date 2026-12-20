# Projections onto admissible direct factors

Let $A$ be a group acting by automorphisms on a group $G$. Call a subgroup admissible if it is invariant under $A$.
Suppose $G$ is an internal direct product of admissible subgroups $G_1,\ldots,G_s$, where $s\ge 1$.
For $1\le i\le s$, let $p_i:G\to G$ send $x_1\cdots x_s$ to $x_i$, with $x_j\in G_j$.

Then $p_i$ is an admissible normal endomorphism: it is a homomorphism commuting with the action of $A$
and with every inner automorphism of $G$.

## Depends on

- [Group with operators](../group-with-operators.md)
- [Admissible subgroup of a group with operators](../admissible-subgroup.md)
- [Recognition of a finite internal direct product](../../../group-basics/products-and-standard-examples/recognizing-a-finite-internal-direct-product.md)
- [Equivariant monoid homomorphism](../admissible-homomorphism.md)
- [Conjugation homomorphism from a group to its automorphism group](../../../automorphisms/inner-automorphisms-and-characteristic-subgroups/conjugation-homomorphism-to-the-automorphism-group.md)

## Proof depends on

- [Normal subgroup](../../../group-basics/normal-subgroup.md)

## Expansion

Separate uniqueness of the coordinates from their transformation under each operator and each conjugation.
Identify the kernel of the projection with the product of the other factors, including the empty product.

## Sources

- The result is derived here. For actions and equivariant maps only: the mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`MulDistribMulAction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Defs.lean#L626) and [`MulDistribMulActionHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Hom.lean#L603).
