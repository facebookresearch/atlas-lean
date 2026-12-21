# Monoids

A monoid structure on a set $M$ consists of an associative multiplication, a two-sided identity $1$, and powers $a^n$ for $a\in M$ and $n\in\mathbb N$ satisfying $a^0=1$ and $a^{n+1}=a^n a$.

## Idea

Think of $a^n$ as a block of $n$ equal factors. Joining two blocks gives $a^{m+n}=a^m a^n$, including the case of an empty block.

Sources:

- [Mathlib, `Monoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L388 "Monoid").
- [Mathlib, `pow_add`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L447 "pow_add").

## Statements

- [Associative multiplication with identity and natural powers](associative-multiplication-with-identity-and-nat.md)
- [Adding exponents in a monoid](adding-exponents-in-a-monoid.md) — This explains how the powers in the monoid structure behave when two strings of equal factors are concatenated.
