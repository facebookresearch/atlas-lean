# Monoid actions preserving zero

A monoid $M$ with absorbing zero acts with zero on a set $X$ with a distinguished element $0_X$ when its operation has the action laws $1\cdot x=x$ and $(ab)\cdot x=a\cdot(b\cdot x)$, and obeys both $a\cdot 0_X=0_X$ and $0_M\cdot x=0_X$ for every $a,b\in M$ and $x\in X$.

## Idea

Every scalar fixes one distinguished point, the zero of the space. The zero scalar does more: it sends every point to that distinguished point.

Source: Mathlib, [`MulActionWithZero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Action/Defs.lean#L185 "MulActionWithZero").

## Statements

- [The two zero laws for a monoid action](two-zero-laws.md)

## In Mathlib

- [Pointwise scalar multiplication on zero-preserving maps](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Action/Hom.lean#L31 "ZeroHom.smul_apply")
- [Lifting a monoid action with zero to the opposite of an additive monoid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Action/Opposite.lean#L50 "MulOpposite.instMulActionWithZero")
- [Transport across a bijection preserving zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Action/TransferInstance.lean#L44 "Equiv.mulActionWithZero")
