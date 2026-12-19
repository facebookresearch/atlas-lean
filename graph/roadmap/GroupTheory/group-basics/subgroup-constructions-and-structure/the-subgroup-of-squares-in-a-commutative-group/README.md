# The subgroup of squares in a commutative group

For an abelian group $G$, the square subgroup of $G$ is the subgroup with underlying set $\{g^2:g\in G\}$. Multiplication, identity and inversion are inherited from $G$: the product of $x^2$ and $y^2$ is $(xy)^2$, the identity is $1_G$, and the inverse of $x^2$ is $(x^{-1})^2$.

## Idea

Think of the squaring map. Commutativity lets the two copies of each factor be regrouped, so multiplying elements of its image does not require choosing a preferred square root.

## Statements

- [The square subgroup](the-square-subgroup.md) — `Subgroup.square`.

## In Mathlib

- [Membership in the square subgroup](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subgroup/Even.lean#L89 "Subgroup.mem_square")
