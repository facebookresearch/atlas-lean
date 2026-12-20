# Product formula for number fields

For a number field $K$ and $x\in K$ with $x\ne0$, multiply the archimedean absolute values of $x$, counting each real place once and each complex place twice, and then multiply by the normalized absolute values at all finite places. The result is $1$. At a finite prime $\mathfrak p$ the normalization is $(\#(\mathcal O_K/\mathfrak p))^{-\operatorname{ord}_{\mathfrak p}(x)}$, where the exponent uses the valuation taking a uniformizer to one. The finite-place product multiplies the factors different from $1$ if there are finitely many; by convention it equals $1$ if there are infinitely many.

## Idea

For a rational prime viewed in the rational field, its archimedean size and its reciprocal size at the corresponding finite place cancel.

## Statements

- [The normalized product over the places](the-normalized-product-over-the-places.md) — `NumberField.prod_abs_eq_one`.

## In Mathlib

- [For a nonzero field element, only finitely many finite places give an absolute value different from one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/NumberField/Completion/FinitePlace.lean#L361 "NumberField.FinitePlace.hasFiniteMulSupport").
