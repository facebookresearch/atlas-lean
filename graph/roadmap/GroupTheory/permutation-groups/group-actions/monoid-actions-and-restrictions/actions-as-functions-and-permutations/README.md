# Actions as functions and permutations

Given a monoid $M$ acting on a set $X$, the action defines a monoid homomorphism from $M$ to the monoid of functions $X\to X$, with composition as multiplication and the identity function as unit. It sends $m$ to the function $x\mapsto m\cdot x$.

## Idea

Fix $m$ and let the point vary: the action gives one self-map for each $m$. The action law says that applying $n$ first and then $m$ is represented by the single element $mn$.

Source: Mathlib, [`MulAction.toEndHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/End.lean#L151 "MulAction.toEndHom").

## Statements

- [The homomorphism from an acting monoid to self-maps](action-homomorphism.md)
- [The permutation induced by a group element](permutation-of-points.md) — for a group, the inverse element supplies an inverse self-map.

## In Mathlib

- [The corresponding action on the opposite type](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Opposite.lean#L45 "MulOpposite.instMulAction")
- [Transporting a monoid action across a bijection](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/TransferInstance.lean#L30 "Equiv.mulAction")
- [Evaluation of an additive monoid endomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Action/End.lean#L69 "AddMonoid.End.smul_def")
