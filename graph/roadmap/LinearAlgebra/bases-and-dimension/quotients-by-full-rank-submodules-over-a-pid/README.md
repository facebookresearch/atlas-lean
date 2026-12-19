# Quotients by full-rank submodules over a PID

Let $M$ have a basis on a finite index set over a principal ideal domain $R$, and let $N$ be a submodule with the same finite rank as $M$. Its Smith coefficients $d_i$, the diagonal entries of the inclusion in Smith normal form relative to that basis, give an $R$-linear equivalence between $M/N$ and the product of the modules $R/(d_i)$ over the basis indices.

## Idea

In Smith coordinates each quotient relation involves just one coordinate. The factors can therefore be read separately.

## Statements

- [Smith factors of a full-rank quotient](smith-factors-of-a-full-rank-quotient.md) (`Submodule.quotientEquivPiSpan`)

## In Mathlib

- [`Ideal.quotientEquivPiSpan`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/FreeModule/IdealQuotient.lean#L31 "Ideal.quotientEquivPiSpan"): the corresponding product decomposition for an ideal quotient.
- [`associated_norm_prod_smith`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/FreeModule/Norm.lean#L28 "associated_norm_prod_smith"): the norm of a nonzero element and the Smith coefficients of its principal ideal.
