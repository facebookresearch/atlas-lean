# Primitivity of an additive character

Let $R$ be a commutative ring, $A$ a commutative monoid and $\psi:R\to A$ a character taking addition to multiplication and zero to one. It is primitive if for every nonzero $a\in R$ the character $x\mapsto\psi(ax)$ is not identically one.

## Idea

This tests entire principal ideals rather than testing just one value at $a$: another multiple of $a$ can be detected even when $\psi(a)=1$.

## Statements

- [Detecting every nonzero multiplier by an additive character](detecting-every-nonzero-multiplier-by-an-additiv.md) — `AddChar.IsPrimitive`.
- [Sum of a multiplicative shift of a primitive additive character](sum-mul-shift.md) — `AddChar.sum_mulShift`.

## In Mathlib

- [`AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LegendreSymbol/Complex.lean#L38 "AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive") — primitivity of the chosen complex character of a finite field.
