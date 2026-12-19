# Bijective multiplication characterizes units

Let $M$ be a monoid and $a\in M$. The element $a$ has a two-sided inverse if and only if the function $M\to M$, $x\mapsto ax$, is bijective.

## Idea

Surjectivity supplies a candidate inverse by solving $ax=1$. Injectivity then allows one to compare $xa$ with $1$ after multiplying each on the left by $a$, which verifies the other inverse equation.

Source: [Mathlib, `IsUnit.isUnit_iff_mulLeft_bijective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Units/Basic.lean#L279 "IsUnit.isUnit_iff_mulLeft_bijective").

## Statements

- [A unit test using left translation](a-unit-test-using-left-translation.md)
- [The unit test using right translation](the-unit-test-using-right-translation.md) — This gives the right-handed version of the translation test, without assuming that multiplication commutes.

## In Mathlib

- [The two inverse equations for an element to be a unit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Units/Defs.lean#L370 "isUnit_iff_exists")
