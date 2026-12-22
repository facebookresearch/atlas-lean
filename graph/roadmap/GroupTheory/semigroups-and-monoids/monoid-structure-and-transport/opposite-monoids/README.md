# Opposite monoids

Let $M$ be a monoid. The opposite monoid has a copy $x^{\mathrm{op}}$ of each element $x$ of $M$, with multiplication $x^{\mathrm{op}}y^{\mathrm{op}}=(yx)^{\mathrm{op}}$, identity $1^{\mathrm{op}}$, and natural powers $(x^{\mathrm{op}})^n=(x^n)^{\mathrm{op}}$.

## Idea

Taking the opposite twice restores the order of every product. The map tagging an element twice is consequently a multiplicative equivalence, even for a multiplication with no identity.

Sources:

- [Mathlib, `MulOpposite.instMonoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Opposite.lean#L107 "MulOpposite.instMonoid").
- [Mathlib, `MulEquiv.opOp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Equiv/Opposite.lean#L178 "MulEquiv.opOp").

## Statements

- [Reversing the product while keeping the identity](reversing-the-product-while-keeping-the-identity.md)
- [The double opposite is multiplicatively equivalent to the original](the-double-opposite-is-multiplicatively-equivale.md) — Applied twice, reversal preserves the product even without the monoid laws.

## In Mathlib

- [How the opposite tag acts on a product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Opposites.lean#L221 "MulOpposite.op_mul")
- [The opposite construction with an absorbing zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Opposite.lean#L38 "MulOpposite.instMonoidWithZero")
