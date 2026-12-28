# Coordinatewise actions on products

Let $I$ be a set indexing a family of sets $X_i$ in a common universe, and let a monoid $M$ act on each $X_i$. On the Cartesian product $\prod_{i\in I} X_i$, the action of $m\in M$ takes a tuple $x$ to the tuple with $i$th coordinate $m\cdot x_i$. The identity and multiplication act according to the corresponding laws in each coordinate. This includes the empty family.

## Idea

For a product with two coordinates, a single scalar moves both coordinates at once. Successive actions agree with multiplication of scalars because that law holds in each coordinate.

Source: Mathlib, [`Pi.mulAction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Pi.lean#L98 "Pi.mulAction").

## Statements

- [Action on the product of a family of sets](product-of-a-family.md)
- [Diagonal monoid action on a pair](product-of-two.md) — gives the binary form, where the two coordinates may belong to different sets.

## In Mathlib

- [Actions with zero on a product of pointed sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Action/Pi.lean#L78 "Pi.mulActionWithZero")
- [Actions with zero on a pair of pointed sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Action/Prod.lean#L63 "Prod.mulActionWithZero")
