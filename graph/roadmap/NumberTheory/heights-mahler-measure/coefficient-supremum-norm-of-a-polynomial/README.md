# Coefficient supremum norm of a polynomial

For a polynomial $P$ over a seminormed ring, its coefficient supremum norm is the largest norm of a nonzero coefficient, or $0$ if $P=0$. The defining Gauss seminorm uses radius one, so each coefficient has weight one.

## Idea

The degree tells you where the coefficients stop, but not how large any of them are. At radius one no power of the radius changes their relative sizes.

## Statements

- [The largest norm among the coefficients](the-largest-norm-among-the-coefficients.md) — `Polynomial.supNorm`.

## In Mathlib

- [`Polynomial.supNorm_def'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Polynomial/Norm.lean#L55 "Polynomial.supNorm_def'") — finite-support maximum with the zero case.
