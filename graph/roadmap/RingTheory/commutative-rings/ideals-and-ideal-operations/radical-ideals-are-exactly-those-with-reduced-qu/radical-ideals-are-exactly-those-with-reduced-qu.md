# Radical ideals are exactly those with reduced quotient

Let $I$ be an ideal in a commutative ring $R$. The ideal is radical, meaning that $x\in I$ whenever a positive power of $x\in R$ lies in $I$, if and only if the quotient ring $R/I$ is reduced, meaning that no nonzero quotient element has a positive power equal to zero. This includes $I=R$, where $R/I$ is the zero ring, which is reduced.

## Sources

- Mathlib, [`Ideal.isRadical_iff_quotient_reduced`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Nilpotent.lean#L20 "Ideal.isRadical_iff_quotient_reduced").
