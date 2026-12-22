# Liouville approximation forces transcendence

Suppose that for each natural $n$ there are integers $a,b$ with $b>1$, $x\ne a/b$, and $|x-a/b|<b^{-n}$ for the given real $x$. Then no nonzero polynomial with integer coefficients vanishes at $x$.

## Idea

For an algebraic root, fixed polynomial degree limits how small a nonzero value at a rational input can be relative to its denominator. The unbounded choice of exponent is what puts Liouville approximation beyond that limit.

## Statements

- [No algebraic real admits approximations of every order](no-algebraic-real-admits-approximations-of-every.md) — `Liouville.transcendental`.

## In Mathlib

- [`Liouville`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Transcendental/Liouville/Basic.lean#L36 "Liouville") — exact rational-approximation condition.
- [`Transcendental.irrational`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Real/Irrational.lean#L47 "Transcendental.irrational") — transcendence implies irrationality.
