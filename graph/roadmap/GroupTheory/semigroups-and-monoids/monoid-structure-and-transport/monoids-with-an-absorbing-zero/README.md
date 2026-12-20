# Monoids with an absorbing zero

A monoid with zero on a set $M$ has an associative multiplication, a two-sided identity $1$, and an element $0$ satisfying $0x=x0=0$ for every $x\in M$. Its natural powers obey $x^0=1$ and $x^{n+1}=x^n x$. The definition allows $0=1$.

## Idea

If the absorbing element were also the identity, multiplying by it would both preserve every element and send every element to zero. Thus the two can coincide only when the entire carrier has one element.

Sources:

- [Mathlib, `MonoidWithZero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L125 "MonoidWithZero").
- [Mathlib, `subsingleton_iff_zero_eq_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Basic.lean#L117 "subsingleton_iff_zero_eq_one").

## Statements

- [A monoid with an element absorbing on both sides](a-monoid-with-an-element-absorbing-on-both-sides.md)
- [When zero and one coincide](when-zero-and-one-coincide.md) — This settles the degenerate case of the structure and shows that its conclusion uses only the identity and absorption laws.

## In Mathlib

- [Nonvanishing of one when the carrier is nontrivial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/NeZero.lean#L30 "NeZero.one")
- [Inheriting cancellation of a nonzero left factor on a multiplication-closed subset containing zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Submonoid/CancelMulZero.lean#L26 "MulZeroMemClass.isLeftCancelMulZero")
