# The normalized product over the places

For a number field $K$ and $x\in K$ with $x\ne0$, multiply the archimedean absolute values of $x$, counting each real place once and each complex place twice, and then multiply by the normalized absolute values at all finite places. The result is $1$. At a finite prime $\mathfrak p$ the normalization is $(\#(\mathcal O_K/\mathfrak p))^{-\operatorname{ord}_{\mathfrak p}(x)}$, where the exponent uses the valuation taking a uniformizer to one. The finite-place product multiplies the factors different from $1$ if there are finitely many; by convention it equals $1$ if there are infinitely many.

## Sources

Source: Mathlib, [`NumberField.prod_abs_eq_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/NumberField/ProductFormula.lean#L98 "NumberField.prod_abs_eq_one").
