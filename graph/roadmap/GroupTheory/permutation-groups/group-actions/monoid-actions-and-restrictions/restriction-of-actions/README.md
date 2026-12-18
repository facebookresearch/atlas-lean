# Restriction of actions

Let $M$ and $N$ be monoids, let $M$ act on a set $X$, and let $h:N\to M$ be a monoid homomorphism. The induced action of $N$ on $X$ is defined by $n\cdot x=h(n)\cdot x$.

## Idea

The points do not change when the acting monoid changes. In the subgroup example, the homomorphism is just inclusion, so each subgroup element still sends a point to its old image.

Source: Mathlib, [`MulAction.compHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Hom.lean#L47 "MulAction.compHom").

## Statements

- [Pulling an action back along a homomorphism](along-a-homomorphism.md)
- [Restriction to a subgroup agrees with the ambient action](subgroup-action.md) — restriction along the inclusion of a subgroup.

## In Mathlib

- [Restricting scalars to a submonoid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Submonoid/MulAction.lean#L101 "Submonoid.smul_def")
- [Restriction of a distributive action to a submonoid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Submonoid/DistribMulAction.lean#L30 "Submonoid.distribMulAction")
