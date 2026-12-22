# Left inverses of elements of a submonoid

Let $S$ be a submonoid of a monoid $M$. Its submonoid of left inverses consists of the $x\in M$ such that $xy=1$ for some $y\in S$. The product and identity are those of $M$; there is no requirement that $yx=1$.

## Idea

In a group this construction simply takes the pointwise inverse of the submonoid. The left-sided equation is what still makes sense when not every ambient element is invertible.

Sources:

- [Mathlib, `Submonoid.leftInv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Submonoid/Inverses.lean#L69 "Submonoid.leftInv").
- [Mathlib, `Submonoid.leftInv_eq_inv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Submonoid/Inverses.lean#L194 "Submonoid.leftInv_eq_inv").

## Statements

- [The submonoid formed by left inverses](the-submonoid-formed-by-left-inverses.md)
- [Left inverses in a group are pointwise inverses](left-inverses-in-a-group-are-pointwise-inverses.md) — This specializes the left-inverse construction to an ambient group, where the inverse of each element is uniquely determined.
