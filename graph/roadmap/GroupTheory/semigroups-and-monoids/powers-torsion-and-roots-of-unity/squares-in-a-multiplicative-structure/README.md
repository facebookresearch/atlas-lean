# Squares in a multiplicative structure

Let $M$ be a set with a binary multiplication. An element $a\in M$ is a square if $a=rr$ for at least one $r\in M$. No associativity, commutativity or identity is needed.

## Idea

In additive notation the corresponding question is whether an element is a double, $r+r$; for integers this is precisely the test for evenness.

Sources:

- [Mathlib, `IsSquare`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Even.lean#L56 "IsSquare").
- [Mathlib, `Even`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Even.lean#L54 "Even").

## Statements

- [An element that is a square](an-element-that-is-a-square.md)
- [Natural powers preserve squares](natural-powers-preserve-squares.md) — This gives a closure property of the defined subset when the multiplication is that of a monoid: taking any natural power of a square yields another square.
