# Actions of and on units

Let $M$ and $N$ be monoids. Suppose $M$ acts on $N$ so that each scalar preserves products and the identity. There is an action of $M$ on the group of units of $N$ that also preserves products and the identity. It sends a unit $u$ under $m$ to the unit with value $m\cdot u$ and inverse value $m\cdot u^{-1}$.

## Idea

To track a unit, track two elements at once: the element and its inverse. Since the scalar preserves products and one, their two images still multiply to one in either order.

Source: Mathlib, [`Units.mulDistribMulActionRight`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Units.lean#L150 "Units.mulDistribMulActionRight").

## Statements

- [Induced multiplicative action on the units of a monoid](acting-on-units.md)

## In Mathlib

- [A unit acts through its underlying scalar](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Units.lean#L35 "Units.smul_def")
- [The unit attached to a nonzero scalar acts by that scalar](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Action/Units.lean#L52 "Units.smul_mk0")
