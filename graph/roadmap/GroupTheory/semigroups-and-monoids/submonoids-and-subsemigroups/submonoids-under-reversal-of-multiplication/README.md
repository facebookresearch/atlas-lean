# Submonoids under reversal of multiplication

Let $M$ be a set with a binary multiplication and a two-sided identity $1$; the multiplication need not be associative. Give the same set the opposite multiplication $x\circ y=yx$ and the same identity. Taking a submonoid to the same subset with this reversed product defines an order isomorphism for inclusion between the submonoids of $M$ and those of its opposite; reversing once more is the inverse map.

## Idea

If $x$ and $y$ belong to a submonoid, closure already puts $yx$ in it. Reversing multiplication therefore changes how two elements are multiplied, not which subsets qualify.

Sources:

- [Mathlib, `Submonoid.opEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Submonoid/MulOpposite.lean#L88 "Submonoid.opEquiv").
- [Mathlib, `Submonoid.op`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Submonoid/MulOpposite.lean#L34 "Submonoid.op").

## Statements

- [Order isomorphism with submonoids of the opposite](order-isomorphism-with-submonoids-of-the-opposit.md)
- [Reversal for multiplication-closed subsets](reversal-for-multiplication-closed-subsets.md) — Dropping the identity requirement gives the same carrier correspondence for all multiplication-closed subsets.
