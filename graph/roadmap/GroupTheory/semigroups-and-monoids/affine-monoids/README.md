# Affine monoids

A commutative monoid $M$ is affine when all three conditions hold: a finite subset generates $M$; multiplication admits cancellation; and for every positive integer $n$, the map $x\mapsto x^n$ on $M$ is injective.

## Idea

Two different uniqueness requirements appear: cancellation removes a common factor, while uniqueness of roots compares two equal powers with the same positive exponent.

Source: [Mathlib, `IsAffineMonoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/AffineMonoid/Basic.lean#L28 "IsAffineMonoid").

## Statements

- [The affine condition on a commutative monoid](the-affine-condition-on-a-commutative-monoid.md)
- [Finitely many irreducibles when the only unit is one](finitely-many-irreducibles-when-the-only-unit-is-one.md)
