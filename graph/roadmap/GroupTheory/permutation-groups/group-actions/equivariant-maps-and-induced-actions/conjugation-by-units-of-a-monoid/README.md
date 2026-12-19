# Conjugation by units of a monoid

Let $M$ be a monoid and $U$ its group of units. The conjugation copy of $U$ has the same elements, product and identity as $U$. It acts on $M$ by $u\cdot x=uxu^{-1}$, using the underlying elements of $M$ for $u$ and its inverse. The identity unit acts as the identity and products of units act by composition. Each scalar preserves the multiplication and identity of $M$.

## Idea

The conjugating element must have an inverse; the element being conjugated need not. When two conjugated elements are multiplied, the middle inverse and unit cancel, leaving the conjugate of their product.

Source: Mathlib, [`ConjAct.unitsMulDistribMulAction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/ConjAct.lean#L148 "ConjAct.unitsMulDistribMulAction").

## Statements

- [The unit group acts by multiplicative conjugation](multiplicative-conjugation.md)
- [Multiplicative conjugation action in a group with zero](conjugation-including-zero.md) — extends the action on the underlying set to the zero scalar, which sends $1$ to $0$ rather than preserving the identity.

## In Mathlib

- [The zero-inclusive conjugation action distributes over addition in a division ring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Field/Action/ConjAct.lean#L25 "ConjAct.distribMulAction₀")
