# Product formula for number fields

For a number field $K$ and $x\in K$ with $x\ne0$, multiply the archimedean absolute values of $x$, counting each real place once and each complex place twice, and then multiply by the normalized absolute values at all finite places. The result is $1$. At a finite prime $\mathfrak p$ the normalization is $(\#(\mathcal O_K/\mathfrak p))^{-\operatorname{ord}_{\mathfrak p}(x)}$, where the exponent uses the valuation taking a uniformizer to one. Only finitely many finite places contribute a factor other than $1$.

## Idea

For a rational prime viewed in the rational field, its archimedean size and its reciprocal size at the corresponding finite place cancel.

## Statements

- [The normalized product over the places](the-normalized-product-over-the-places.md) — `NumberField.prod_abs_eq_one`.
